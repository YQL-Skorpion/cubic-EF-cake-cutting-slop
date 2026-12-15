import LeanCubic.LowerBound.Grids
import LeanCubic.LowerBound.Avoidance

/-!
# Section 2.2: Adversary Transcript State Machine, Prefix-Query Reduction, and Lemma 2.3

This module formalizes Section 2.2 ("The transcript", pp. 2–4, lines 104–156) and the
Robertson–Webb to prefix-query reduction (p. 2, line 81 and p. 6, line 224) of
*Optimal Query Complexity of Exact Envy-Free Cake Cutting*:

1. **Prefix queries and shared group cell grids** (`PrefixQuery`, `GroupCell`, `CellsWF`,
   `cellGrid`, `groupValuation`, `splitListAt`).
2. **Adversary transcript state and invariants** (`TransferRecord`, `GroupState`, `AdvState`,
   `initAdvState`, `GroupState.WF`, `AdvState.WF`), including **Eq. (2) (`lb:few`)**,
   **Eq. (4) (`lb:avoid`)**, **Eq. (5) (`lb:size`)**, pairwise transfer separation, and exact
   telescoping cell-length and cell-balance identities for Sections 2.3–2.4.
3. **Adversary step and Lemma 2.3 (`lb:real`)** (`advStep`, `realizeProfile`), proving density
   positivity and normalization, twin-pair valuation equality, uniform valuation on `U`, prefix
   conservation across splits, and exact evaluation/inversion replies.
4. **Robertson–Webb simulation and padded `Q`-query dichotomy**, proving the cut-query target
   perturbation bound and showing that every correct deterministic protocol `P` either uses more
   than `⌊n / 10⌋^3 / 2` Robertson–Webb queries on some profile or yields a valid `Q`-query padded
   final state `stF` realizing a halting complete, envy-free transcript.
-/

namespace LeanCubic.LowerBound

open Set MeasureTheory
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Prefix Queries and Shared Group Cell Grids -/

/-- A prefix query addressed to `buyer : Fin n` (Section 2.2, p. 2, line 81):
* `eval buyer x`: evaluate cumulative value `V_buyer([0, x])`.
* `inv buyer target`: invert `V_buyer` at cumulative value `target`, returning `x ∈ [0, 1]`
  with `V_buyer([0, x]) = target`. -/
inductive PrefixQuery (n : ℕ) where
  | eval (buyer : Fin n) (x : ℝ)
  | inv (buyer : Fin n) (target : ℝ)

namespace PrefixQuery

/-- The buyer addressed by a prefix query. -/
def buyer {n : ℕ} : PrefixQuery n → Fin n
  | .eval a _ => a
  | .inv a _ => a

/-- Validity of a prefix query: evaluation coordinate or inversion target lies in `Cake = [0, 1]`. -/
def Valid {n : ℕ} : PrefixQuery n → Prop
  | .eval _ x => x ∈ Cake
  | .inv _ target => target ∈ Cake

end PrefixQuery

/-- A cell `[left, right]` in a selected group's shared grid, carrying a persistent `name : ℕ`
and balance `bal : ℝ` (`β(C)` in Section 2.2, p. 3, line 115). -/
structure GroupCell where
  left : ℝ
  right : ℝ
  name : ℕ
  bal : ℝ

namespace GroupCell

/-- Length `|C| = right - left` of a group cell. -/
def len (c : GroupCell) : ℝ :=
  c.right - c.left

/-- Closed interval `[c.left, c.right]` of a group cell. -/
def Icc (c : GroupCell) : Set ℝ :=
  Set.Icc c.left c.right

/-- Open interval `(c.left, c.right)` of a group cell. -/
def Ioo (c : GroupCell) : Set ℝ :=
  Set.Ioo c.left c.right

/-- Constant density `1 + σ * (β(C) / |C|)` of cell `c` for a group member of sign `σ`. -/
noncomputable def density (c : GroupCell) (σ : ℝ) : ℝ :=
  1 + σ * (c.bal / c.len)

/-- Signed cell value `|C| + σ * β(C)` of cell `c` for a group member of sign `σ`. -/
def signedVal (c : GroupCell) (σ : ℝ) : ℝ :=
  c.len + σ * c.bal

lemma density_mul_len {c : GroupCell} (hlen : 0 < c.len) (σ : ℝ) :
    c.density σ * c.len = c.signedVal σ := by
  unfold density signedVal
  have hne : c.len ≠ 0 := ne_of_gt hlen
  field_simp [hne]

@[simp]
lemma density_zero (c : GroupCell) : c.density 0 = 1 := by
  simp [density]

@[simp]
lemma signedVal_zero (c : GroupCell) : c.signedVal 0 = c.len := by
  simp [signedVal]

end GroupCell

/-- Ordered list of grid coordinates `[0, c_0.right, ..., c_{m-1}.right]` of a cell list. -/
def cellPtsList (cells : List GroupCell) : List ℝ :=
  0 :: cells.map GroupCell.right

@[simp]
lemma cellPtsList_length (cells : List GroupCell) :
    (cellPtsList cells).length = cells.length + 1 := by
  simp [cellPtsList]

/-- Finite set of grid endpoints associated with `cells`. -/
def cellGrid (cells : List GroupCell) : Finset ℝ :=
  (cellPtsList cells).toFinset

/-- Well-formedness of `cells : List GroupCell` as a contiguous, strictly increasing partition
of `Cake = [0, 1]`. -/
structure CellsWF (cells : List GroupCell) : Prop where
  nonempty : cells ≠ []
  first_left : ∀ h : 0 < cells.length, (cells[0]'h).left = 0
  last_right : ∀ h : cells.length - 1 < cells.length, (cells[cells.length - 1]'h).right = 1
  adj : ∀ (i : ℕ) (h : i + 1 < cells.length),
    (cells[i]'(Nat.lt_of_succ_lt h)).right = (cells[i + 1]'h).left
  lt : ∀ c ∈ cells, c.left < c.right

namespace CellsWF

lemma length_pos {cells : List GroupCell} (hc : CellsWF cells) : 0 < cells.length :=
  List.length_pos_iff.mpr hc.nonempty

lemma cell_len_pos {cells : List GroupCell} (hc : CellsWF cells) {c : GroupCell}
    (hmem : c ∈ cells) : 0 < c.len :=
  sub_pos.mpr (hc.lt c hmem)

lemma getElem_len_pos {cells : List GroupCell} (hc : CellsWF cells) (i : ℕ)
    (hi : i < cells.length) : 0 < (cells[i]'hi).len :=
  hc.cell_len_pos (List.getElem_mem hi)

lemma cellPtsList_get_left {cells : List GroupCell} (hc : CellsWF cells) (i : ℕ)
    (hi : i < cells.length) :
    (cellPtsList cells)[i]'(by simp; omega) = (cells[i]'hi).left := by
  cases i with
  | zero =>
      simpa [cellPtsList] using (hc.first_left hi).symm
  | succ j =>
      have hj : j + 1 < cells.length := hi
      have h1 : (cellPtsList cells)[j + 1]'(by simp; omega) =
          (cells[j]'(Nat.lt_of_succ_lt hj)).right := by
        simp [cellPtsList]
      rw [h1, hc.adj j hj]

lemma cellPtsList_get_right {cells : List GroupCell} (_hc : CellsWF cells) (i : ℕ)
    (hi : i < cells.length) :
    (cellPtsList cells)[i + 1]'(by simp; omega) = (cells[i]'hi).right := by
  simp [cellPtsList]

lemma cellPtsList_zero {cells : List GroupCell} (_hc : CellsWF cells) :
    (cellPtsList cells)[0]'(by simp) = 0 :=
  rfl

lemma cellPtsList_last {cells : List GroupCell} (hc : CellsWF cells) :
    (cellPtsList cells)[cells.length]'(by simp) = 1 := by
  have hpos := hc.length_pos
  have hidx : cells.length = (cells.length - 1) + 1 := by omega
  have hlt : cells.length - 1 < cells.length := by omega
  have hget : (cellPtsList cells)[(cells.length - 1) + 1]'(by simp; omega) =
      (cells[cells.length - 1]'hlt).right := by
    simp [cellPtsList]
  have heq : (cellPtsList cells)[cells.length]'(by simp) =
      (cellPtsList cells)[(cells.length - 1) + 1]'(by simp; omega) := by
    congr 1
  rw [heq, hget, hc.last_right hlt]

lemma cellPtsList_lt_succ {cells : List GroupCell} (hc : CellsWF cells) (i : ℕ)
    (hi : i < cells.length) :
    (cellPtsList cells)[i]'(by simp; omega) <
      (cellPtsList cells)[i + 1]'(by simp; omega) := by
  rw [hc.cellPtsList_get_left i hi, hc.cellPtsList_get_right i hi]
  exact hc.lt _ (List.getElem_mem hi)

lemma cellPtsList_strictMono {cells : List GroupCell} (hc : CellsWF cells) :
    ∀ {i j : ℕ} (hij : i < j) (hj : j < (cellPtsList cells).length),
      (cellPtsList cells)[i]'(lt_trans hij hj) < (cellPtsList cells)[j]'hj := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j' ih =>
      have hj'_lt : j' < cells.length := by
        rw [cellPtsList_length] at hj
        omega
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
      · exact hc.cellPtsList_lt_succ i hj'_lt
      · exact lt_trans (ih hlt (by simp; omega)) (hc.cellPtsList_lt_succ j' hj'_lt)

lemma cellPtsList_mono {cells : List GroupCell} (hc : CellsWF cells)
    {i j : ℕ} (hij : i ≤ j) (hj : j < (cellPtsList cells).length) :
    (cellPtsList cells)[i]'(lt_of_le_of_lt hij hj) ≤ (cellPtsList cells)[j]'hj := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (hc.cellPtsList_strictMono hlt hj).le

lemma cellPtsList_sortedLT {cells : List GroupCell} (hc : CellsWF cells) :
    (cellPtsList cells).SortedLT := by
  rw [List.sortedLT_iff_pairwise]
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  exact hc.cellPtsList_strictMono hij hj

lemma cellPtsList_nodup {cells : List GroupCell} (hc : CellsWF cells) :
    (cellPtsList cells).Nodup :=
  hc.cellPtsList_sortedLT.pairwise.nodup

lemma isGrid {cells : List GroupCell} (hc : CellsWF cells) : IsGrid (cellGrid cells) where
  zero_mem := by
    simp [cellGrid, cellPtsList]
  one_mem := by
    rw [cellGrid, List.mem_toFinset]
    rw [← hc.cellPtsList_last]
    exact List.getElem_mem _
  subset_cake := by
    intro x hx
    rw [cellGrid, List.mem_toFinset] at hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have h0 : (0 : ℝ) ≤ (cellPtsList cells)[j]'hj := by
      simpa [hc.cellPtsList_zero] using hc.cellPtsList_mono (Nat.zero_le j) hj
    have h1 : (cellPtsList cells)[j]'hj ≤ 1 := by
      have hle : j ≤ cells.length := by
        rw [cellPtsList_length] at hj; omega
      simpa [hc.cellPtsList_last] using hc.cellPtsList_mono hle (by simp)
    exact ⟨h0, h1⟩

lemma gridPts_eq {cells : List GroupCell} (hc : CellsWF cells) :
    gridPts (cellGrid cells) = cellPtsList cells := by
  refine (gridPts_sortedLT (cellGrid cells)).eq_of_mem_iff hc.cellPtsList_sortedLT fun x => ?_
  rw [mem_gridPts, cellGrid, List.mem_toFinset]

lemma card_cellGrid {cells : List GroupCell} (hc : CellsWF cells) :
    (cellGrid cells).card = cells.length + 1 := by
  rw [← gridPts_length, hc.gridPts_eq, cellPtsList_length]

lemma numCells_eq {cells : List GroupCell} (hc : CellsWF cells) :
    numCells (cellGrid cells) = cells.length := by
  unfold numCells
  rw [hc.card_cellGrid]
  omega

lemma r_lt_length {cells : List GroupCell} (hc : CellsWF cells)
    (r : Fin (numCells (cellGrid cells))) : r.1 < cells.length := by
  have hr := r.2
  have heq := hc.numCells_eq
  omega

lemma cellLeft_eq {cells : List GroupCell} (hc : CellsWF cells)
    (r : Fin (numCells (cellGrid cells))) :
    cellLeft (cellGrid cells) r = (cells[r.1]'(hc.r_lt_length r)).left := by
  unfold cellLeft
  have hr := hc.r_lt_length r
  have h1 : (gridPts (cellGrid cells))[r.1]'(by rw [gridPts_length]; have := r.2; unfold numCells at this; omega) =
      (cellPtsList cells)[r.1]'(by rw [cellPtsList_length]; omega) := by
    congr 1
    exact hc.gridPts_eq
  rw [h1]
  exact hc.cellPtsList_get_left r.1 hr

lemma cellRight_eq {cells : List GroupCell} (hc : CellsWF cells)
    (r : Fin (numCells (cellGrid cells))) :
    cellRight (cellGrid cells) r = (cells[r.1]'(hc.r_lt_length r)).right := by
  unfold cellRight
  have hr := hc.r_lt_length r
  have h1 : (gridPts (cellGrid cells))[r.1 + 1]'(by rw [gridPts_length]; have := r.2; unfold numCells at this; omega) =
      (cellPtsList cells)[r.1 + 1]'(by rw [cellPtsList_length]; omega) := by
    congr 1
    exact hc.gridPts_eq
  rw [h1]
  exact hc.cellPtsList_get_right r.1 hr

lemma cell_eq {cells : List GroupCell} (hc : CellsWF cells)
    (r : Fin (numCells (cellGrid cells))) :
    cell (cellGrid cells) r = (cells[r.1]'(hc.r_lt_length r)).Icc := by
  unfold cell GroupCell.Icc
  rw [hc.cellLeft_eq r, hc.cellRight_eq r]

lemma openCell_eq {cells : List GroupCell} (hc : CellsWF cells)
    (r : Fin (numCells (cellGrid cells))) :
    openCell (cellGrid cells) r = (cells[r.1]'(hc.r_lt_length r)).Ioo := by
  unfold openCell GroupCell.Ioo
  rw [hc.cellLeft_eq r, hc.cellRight_eq r]

lemma cellLen_eq {cells : List GroupCell} (hc : CellsWF cells)
    (r : Fin (numCells (cellGrid cells))) :
    cellLen (cellGrid cells) r = (cells[r.1]'(hc.r_lt_length r)).len := by
  unfold cellLen GroupCell.len
  rw [hc.cellLeft_eq r, hc.cellRight_eq r]

lemma left_mem_cellGrid {cells : List GroupCell} (hc : CellsWF cells) {c : GroupCell}
    (hmem : c ∈ cells) : c.left ∈ cellGrid cells := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  rw [cellGrid, List.mem_toFinset, ← hc.cellPtsList_get_left i hi]
  exact List.getElem_mem _

lemma right_mem_cellGrid {cells : List GroupCell} (_hc : CellsWF cells) {c : GroupCell}
    (hmem : c ∈ cells) : c.right ∈ cellGrid cells := by
  rw [cellGrid, List.mem_toFinset, cellPtsList]
  exact List.mem_cons_of_mem 0 (List.mem_map_of_mem hmem)

/-- Every point `x ∈ Cake \ cellGrid cells` lies strictly inside a cell `cells[idx]`. -/
lemma exists_unique_open_cell {cells : List GroupCell} (hc : CellsWF cells)
    {x : ℝ} (hxCake : x ∈ Cake) (hxNot : x ∉ cellGrid cells) :
    ∃ idx : ℕ, ∃ hidx : idx < cells.length,
      (cells[idx]'hidx).left < x ∧ x < (cells[idx]'hidx).right := by
  have hxUnion : x ∈ ⋃ r : Fin (numCells (cellGrid cells)), openCell (cellGrid cells) r := by
    rw [hc.isGrid.iUnion_openCell]
    exact ⟨hxCake, hxNot⟩
  obtain ⟨r, hxr⟩ := Set.mem_iUnion.mp hxUnion
  rw [hc.openCell_eq r] at hxr
  exact ⟨r.1, hc.r_lt_length r, hxr.1, hxr.2⟩

end CellsWF

/-! #### Group piecewise-constant valuation and cumulative values -/

/-- Piecewise-constant cell density function on `cellGrid cells` for sign `σ`. -/
noncomputable def groupDensity (cells : List GroupCell) (P : Finset ℝ) (σ : ℝ)
    (r : Fin (numCells P)) : ℝ :=
  if h : r.1 < cells.length then (cells[r.1]'h).density σ else 1

/-- Valuation of a member of sign `σ` on a group with current cells `cells`. -/
noncomputable def groupValuation (cells : List GroupCell) (σ : ℝ) : CakeValuation :=
  if hP : IsGrid (cellGrid cells) then
    piecewiseConstValuation (cellGrid cells) hP (groupDensity cells (cellGrid cells) σ)
  else
    uniformValuation

lemma groupValuation_eq_piecewiseConst {cells : List GroupCell} (hc : CellsWF cells) (σ : ℝ) :
    groupValuation cells σ =
      piecewiseConstValuation (cellGrid cells) hc.isGrid
        (groupDensity cells (cellGrid cells) σ) := by
  simp [groupValuation, hc.isGrid]

lemma groupValuation_zero_eq_uniform (cells : List GroupCell) :
    groupValuation cells 0 = uniformValuation := by
  unfold groupValuation
  split_ifs with hP
  · have hd : groupDensity cells (cellGrid cells) 0 = fun _ => 1 := by
      ext r
      unfold groupDensity
      split_ifs <;> simp
    rw [hd]
    exact piecewiseConstValuation_const_one (cellGrid cells) hP
  · rfl

private lemma sum_fin_eq_list_map_sum {α : Type*} (l : List α) (f : α → ℝ) :
    (∑ i : Fin l.length, f (l[i.1]'i.2)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      have hsucc := Fin.sum_univ_succ (fun i : Fin (rest.length + 1) => f ((a :: rest)[i.1]'i.2))
      simpa [ih] using hsucc

private lemma sum_filter_lt_eq_take_map_sum {α : Type*} (l : List α) (f : α → ℝ) :
    ∀ (k : ℕ) (_hk : k ≤ l.length),
      (∑ i ∈ (Finset.univ : Finset (Fin l.length)).filter (fun i => i.1 < k), f (l[i.1]'i.2)) =
        ((l.take k).map f).sum
  | 0, _ => by simp
  | k + 1, hk => by
      have hk_lt : k < l.length := hk
      let ik : Fin l.length := ⟨k, hk_lt⟩
      have hfilt :
          (Finset.univ : Finset (Fin l.length)).filter (fun i => i.1 < k + 1) =
            insert ik ((Finset.univ : Finset (Fin l.length)).filter (fun i => i.1 < k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, ik]
        omega
      have hnot : ik ∉ (Finset.univ : Finset (Fin l.length)).filter (fun i => i.1 < k) := by
        simp [ik]
      rw [hfilt, Finset.sum_insert hnot, sum_filter_lt_eq_take_map_sum l f k (le_of_lt hk_lt)]
      have htake : (l.take (k + 1)).map f = (l.take k).map f ++ [f (l[k]'hk_lt)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, List.map_append]
        rfl
      rw [htake, List.sum_append]
      simp [ik, add_comm]

lemma groupValuation_isNormalizedPosPiecewiseConst {cells : List GroupCell} (hc : CellsWF cells)
    {a σ : ℝ} (ha0 : 0 ≤ a) (ha : a < 1 / 4) (hσ : |σ| ≤ 1)
    (hratio : ∀ c ∈ cells, |c.bal| / c.len ≤ a)
    (hbal_sum : (cells.map GroupCell.bal).sum = 0) :
    IsNormalizedPosPiecewiseConst (groupValuation cells σ) := by
  let P := cellGrid cells
  have hP : IsGrid P := hc.isGrid
  let d := groupDensity cells P σ
  have hd_pos : ∀ r : Fin (numCells P), 0 < d r := by
    intro r
    have hr : r.1 < cells.length := hc.r_lt_length r
    simp only [d, groupDensity, hr, ↓reduceDIte, GroupCell.density]
    exact cell_density_pos (hc.getElem_len_pos r.1 hr) ha0 ha
      (hratio _ (List.getElem_mem hr)) hσ
  have hsum : ∑ r : Fin (numCells P), d r * cellLen P r = 1 := by
    have hterm : ∀ r : Fin (numCells P),
        d r * cellLen P r =
          cellLen P r + σ * (cells[r.1]'(hc.r_lt_length r)).bal := by
      intro r
      have hr : r.1 < cells.length := hc.r_lt_length r
      simp only [d, groupDensity, hr, ↓reduceDIte]
      rw [hc.cellLen_eq r, GroupCell.density_mul_len (hc.getElem_len_pos r.1 hr),
        GroupCell.signedVal]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, hP.sum_cellLen, ← Finset.mul_sum]
    let e : Fin (numCells P) ≃ Fin cells.length := finCongr hc.numCells_eq
    have hbal0 : (∑ r : Fin (numCells P), (cells[r.1]'(hc.r_lt_length r)).bal) = 0 := by
      have heq := Equiv.sum_comp e (fun i : Fin cells.length => (cells[i.1]'i.2).bal)
      simpa [e, hbal_sum] using heq.trans (sum_fin_eq_list_map_sum cells GroupCell.bal)
    rw [hbal0, mul_zero, add_zero]
  exact ⟨P, hP, d, hd_pos, hsum, groupValuation_eq_piecewiseConst hc σ⟩

lemma groupValuation_val_cake {cells : List GroupCell} (hc : CellsWF cells)
    {a σ : ℝ} (ha0 : 0 ≤ a) (ha : a < 1 / 4) (hσ : |σ| ≤ 1)
    (hratio : ∀ c ∈ cells, |c.bal| / c.len ≤ a)
    (hbal_sum : (cells.map GroupCell.bal).sum = 0) :
    (groupValuation cells σ).val Cake = 1 := by
  obtain ⟨P, hP, d, hd_pos, hsum, heq⟩ :=
    groupValuation_isNormalizedPosPiecewiseConst hc ha0 ha hσ hratio hbal_sum
  rw [heq]
  exact piecewiseConstValuation_val_cake_eq_one P hP d (fun r => (hd_pos r).le) hsum

/-- Exact cumulative value `(groupValuation cells σ).val [0, x]` when `x` lies in `cells[idx]`. -/
lemma groupValuation_val_Icc_zero_of_mem_cell {cells : List GroupCell} (hc : CellsWF cells)
    {a σ : ℝ} (ha0 : 0 ≤ a) (ha : a < 1 / 4) (hσ : |σ| ≤ 1)
    (hratio : ∀ c ∈ cells, |c.bal| / c.len ≤ a)
    (idx : ℕ) (hidx : idx < cells.length)
    {x : ℝ} (hxL : (cells[idx]'hidx).left ≤ x) (hxR : x ≤ (cells[idx]'hidx).right) :
    (groupValuation cells σ).val (Set.Icc 0 x) =
      ((cells.take idx).map (fun c => c.signedVal σ)).sum +
        (cells[idx]'hidx).density σ * (x - (cells[idx]'hidx).left) := by
  let P := cellGrid cells
  have hP : IsGrid P := hc.isGrid
  let d := groupDensity cells P σ
  have hd_nn : ∀ r : Fin (numCells P), 0 ≤ d r := by
    intro r
    have hr : r.1 < cells.length := hc.r_lt_length r
    simp only [d, groupDensity, hr, ↓reduceDIte, GroupCell.density]
    exact (cell_density_pos (hc.getElem_len_pos r.1 hr) ha0 ha
      (hratio _ (List.getElem_mem hr)) hσ).le
  let r₀ : Fin (numCells P) := ⟨idx, by rw [hc.numCells_eq]; exact hidx⟩
  have hxL' : cellLeft P r₀ ≤ x := by simpa [P, r₀, hc.cellLeft_eq] using hxL
  have hxR' : x ≤ cellRight P r₀ := by simpa [P, r₀, hc.cellRight_eq] using hxR
  rw [groupValuation_eq_piecewiseConst hc σ,
      piecewiseConstValuation_val_Icc_zero_of_mem_cell P hP d hd_nn r₀ hxL' hxR']
  congr 1
  · let e : Fin (numCells P) ≃ Fin cells.length := finCongr hc.numCells_eq
    have hsum_eq :
        (∑ r ∈ (Finset.univ : Finset (Fin (numCells P))).filter (· < r₀), d r * cellLen P r) =
        ∑ i ∈ (Finset.univ : Finset (Fin cells.length)).filter (fun i => i.1 < idx),
          (cells[i.1]'i.2).signedVal σ := by
      refine Finset.sum_bij (fun r _ => e r) ?_ ?_ ?_ ?_
      · intro r hr
        have hlt : r < r₀ := (Finset.mem_filter.mp hr).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      · intro r₁ _ r₂ _ heq
        exact e.injective heq
      · intro j hj
        refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
        have hlt : j.1 < idx := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      · intro r _
        have hr : r.1 < cells.length := hc.r_lt_length r
        simp only [d, groupDensity, hr, ↓reduceDIte, e, finCongr_apply, Fin.val_cast]
        rw [hc.cellLen_eq r, GroupCell.density_mul_len (hc.getElem_len_pos r.1 hr)]
    rw [hsum_eq, sum_filter_lt_eq_take_map_sum cells (fun c => c.signedVal σ) idx (le_of_lt hidx)]
  · simp only [d, groupDensity, r₀, hidx, ↓reduceDIte]
    rw [hc.cellLeft_eq r₀]

/-- Exact cumulative value at the `k`-th grid coordinate `(cellPtsList cells)[k]`
(`0 ≤ k ≤ cells.length`). -/
lemma groupValuation_val_Icc_zero_pts {cells : List GroupCell} (hc : CellsWF cells)
    {a σ : ℝ} (ha0 : 0 ≤ a) (ha : a < 1 / 4) (hσ : |σ| ≤ 1)
    (hratio : ∀ c ∈ cells, |c.bal| / c.len ≤ a)
    (k : ℕ) (hk : k ≤ cells.length) :
    (groupValuation cells σ).val
        (Set.Icc 0 ((cellPtsList cells)[k]'(by simp; omega))) =
      ((cells.take k).map (fun c => c.signedVal σ)).sum := by
  cases k with
  | zero =>
      simp [hc.cellPtsList_zero]
  | succ idx =>
      have hidx : idx < cells.length := Nat.lt_of_succ_le hk
      have hpt : (cellPtsList cells)[idx + 1]'(by simp; omega) = (cells[idx]'hidx).right :=
        hc.cellPtsList_get_right idx hidx
      rw [hpt,
          groupValuation_val_Icc_zero_of_mem_cell hc ha0 ha hσ hratio idx hidx
            (hc.lt _ (List.getElem_mem hidx)).le le_rfl]
      have hmul : (cells[idx]'hidx).density σ *
          ((cells[idx]'hidx).right - (cells[idx]'hidx).left) =
          (cells[idx]'hidx).signedVal σ :=
        GroupCell.density_mul_len (hc.getElem_len_pos idx hidx) σ
      have htake :
          (cells.take (idx + 1)).map (fun c => c.signedVal σ) =
            (cells.take idx).map (fun c => c.signedVal σ) ++
              [(cells[idx]'hidx).signedVal σ] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hidx, List.map_append]
        rfl
      rw [hmul, htake, List.sum_append]
      simp

/-! #### Splitting a cell in a `List GroupCell` -/

/-- Replace the `idx`-th element of `l` by the two elements `cL` and `cR`. -/
def splitListAt {α : Type*} (l : List α) (idx : ℕ) (cL cR : α) : List α :=
  l.take idx ++ [cL, cR] ++ l.drop (idx + 1)

lemma list_eq_take_singleton_drop {α : Type*} (l : List α) {idx : ℕ} (hidx : idx < l.length) :
    l = l.take idx ++ [l[idx]'hidx] ++ l.drop (idx + 1) := by
  conv_lhs => rw [← List.take_append_drop idx l, List.drop_eq_getElem_cons hidx]
  simp

@[simp]
lemma splitListAt_length {α : Type*} (l : List α) {idx : ℕ} (hidx : idx < l.length)
    (cL cR : α) :
    (splitListAt l idx cL cR).length = l.length + 1 := by
  simp only [splitListAt, List.length_append, List.length_take, List.length_drop,
    List.length_cons, List.length_nil]
  omega

lemma mem_splitListAt {α : Type*} {l : List α} {idx : ℕ} {cL cR x : α}
    (hx : x ∈ splitListAt l idx cL cR) :
    x = cL ∨ x = cR ∨ x ∈ l := by
  simp only [splitListAt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (hx1 | rfl | rfl) | hx2
  · exact Or.inr (Or.inr (List.mem_of_mem_take hx1))
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (List.mem_of_mem_drop hx2))

lemma splitListAt_map_sum {α : Type*} (l : List α) {idx : ℕ} (hidx : idx < l.length)
    (cL cR : α) (g : α → ℝ) :
    ((splitListAt l idx cL cR).map g).sum =
      (l.map g).sum - g (l[idx]'hidx) + g cL + g cR := by
  have hmap : l.map g = (l.take idx ++ [l[idx]'hidx] ++ l.drop (idx + 1)).map g :=
    congrArg (List.map g) (list_eq_take_singleton_drop l hidx)
  rw [hmap]
  simp only [splitListAt, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  ring

lemma splitListAt_take_le {α : Type*} (l : List α) {idx k : ℕ} (hidx : idx < l.length)
    (hk : k ≤ idx) (cL cR : α) :
    (splitListAt l idx cL cR).take k = l.take k := by
  have hlen : (l.take idx).length = idx := List.length_take_of_le (le_of_lt hidx)
  unfold splitListAt
  rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_take,
    Nat.min_eq_left hk]

lemma splitListAt_take_succ_idx {α : Type*} (l : List α) {idx : ℕ} (hidx : idx < l.length)
    (cL cR : α) :
    (splitListAt l idx cL cR).take (idx + 1) = l.take idx ++ [cL] := by
  have hlen : (l.take idx).length = idx := List.length_take_of_le (le_of_lt hidx)
  unfold splitListAt
  rw [List.append_assoc, List.take_append]
  simp [hlen]

lemma splitListAt_take_gt {α : Type*} (l : List α) {idx k : ℕ} (hidx : idx < l.length)
    (hk1 : idx + 1 ≤ k) (_hk2 : k ≤ l.length) (cL cR : α) :
    (splitListAt l idx cL cR).take (k + 1) =
      l.take idx ++ [cL, cR] ++ (l.drop (idx + 1)).take (k - (idx + 1)) := by
  have hlen1 : (l.take idx).length = idx := List.length_take_of_le (le_of_lt hidx)
  have hlen2 : (l.take idx ++ [cL, cR]).length = idx + 2 := by simp [hlen1]
  unfold splitListAt
  rw [List.take_append]
  have h1 : (l.take idx ++ [cL, cR]).take (k + 1) = l.take idx ++ [cL, cR] :=
    List.take_of_length_le (by omega)
  have h2 : (k + 1) - (l.take idx ++ [cL, cR]).length = k - (idx + 1) := by omega
  rw [h1, h2]

lemma list_take_gt_eq {α : Type*} (l : List α) {idx k : ℕ} (hidx : idx < l.length)
    (hk1 : idx + 1 ≤ k) :
    l.take k = l.take idx ++ [l[idx]'hidx] ++ (l.drop (idx + 1)).take (k - (idx + 1)) := by
  conv_lhs => rw [list_eq_take_singleton_drop l hidx]
  have hlen1 : (l.take idx).length = idx := List.length_take_of_le (le_of_lt hidx)
  have hlen2 : (l.take idx ++ [l[idx]'hidx]).length = idx + 1 := by
    rw [List.length_append, hlen1]; rfl
  rw [List.take_append]
  have h1 : (l.take idx ++ [l[idx]'hidx]).take k = l.take idx ++ [l[idx]'hidx] :=
    List.take_of_length_le (by omega)
  have h2 : k - (l.take idx ++ [l[idx]'hidx]).length = k - (idx + 1) := by omega
  rw [h1, h2]

lemma splitListAt_getElem {α : Type*} (l : List α) {idx : ℕ} (hidx : idx < l.length)
    (cL cR : α) (i : ℕ) (hi : i < (splitListAt l idx cL cR).length) :
    (splitListAt l idx cL cR)[i]'hi =
      if h1 : i < idx then l[i]'(lt_trans h1 hidx)
      else if i = idx then cL
      else if i = idx + 1 then cR
      else l[i - 1]'(by have := splitListAt_length l hidx cL cR; omega) := by
  have hlen_take : (l.take idx).length = idx := List.length_take_of_le (le_of_lt hidx)
  have hlen_mid : (l.take idx ++ [cL, cR]).length = idx + 2 := by simp [hlen_take]
  have hi' : i < (l.take idx ++ [cL, cR] ++ l.drop (idx + 1)).length := hi
  change (l.take idx ++ [cL, cR] ++ l.drop (idx + 1))[i]'hi' = _
  split_ifs with h1 h2 h3
  · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega), List.getElem_take]
  · subst h2
    rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
    simp [hlen_take]
  · subst h3
    rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
    simp [hlen_take]
  · have hge : idx + 2 ≤ i := by omega
    rw [List.getElem_append_right (by omega), List.getElem_drop]
    congr 1
    omega

lemma CellsWF.split {cells : List GroupCell} (hc : CellsWF cells)
    {idx : ℕ} (hidx : idx < cells.length) {cL cR : GroupCell} {pt : ℝ}
    (hcL_left : cL.left = (cells[idx]'hidx).left) (hcL_right : cL.right = pt)
    (hcR_left : cR.left = pt) (hcR_right : cR.right = (cells[idx]'hidx).right)
    (hptL : (cells[idx]'hidx).left < pt) (hptR : pt < (cells[idx]'hidx).right) :
    CellsWF (splitListAt cells idx cL cR) where
  nonempty := by
    intro h
    have hlen := splitListAt_length cells hidx cL cR
    rw [h] at hlen
    simp at hlen
  first_left := by
    intro h0
    rw [splitListAt_getElem cells hidx cL cR 0 h0]
    by_cases hpos : 0 < idx
    · simp [hpos, hc.first_left (lt_trans hpos hidx)]
    · have hzero : idx = 0 := by omega
      subst hzero
      simp [hcL_left, hc.first_left hidx]
  last_right := by
    intro hlast
    have hlen := splitListAt_length cells hidx cL cR
    have hpos := hc.length_pos
    have hidx_last : (splitListAt cells idx cL cR).length - 1 = cells.length := by omega
    have hget :
        (splitListAt cells idx cL cR)[(splitListAt cells idx cL cR).length - 1]'hlast =
        (splitListAt cells idx cL cR)[cells.length]'(by omega) := by
      congr 1
    rw [hget, splitListAt_getElem cells hidx cL cR cells.length (by omega)]
    have hnot1 : ¬ (cells.length < idx) := by omega
    have hnot2 : ¬ (cells.length = idx) := by omega
    by_cases h3 : cells.length = idx + 1
    · have hn1 : ¬ (idx + 1 < idx) := by omega
      have hn2 : ¬ (idx + 1 = idx) := by omega
      simp only [h3, hn1, hn2, ↓reduceDIte, ↓reduceIte]
      rw [hcR_right]
      have hsub : idx = cells.length - 1 := by omega
      subst hsub
      exact hc.last_right (by omega)
    · simp only [hnot1, hnot2, h3, ↓reduceDIte, ↓reduceIte]
      exact hc.last_right (by omega)
  adj := by
    intro i hi
    have hlen := splitListAt_length cells hidx cL cR
    rw [splitListAt_getElem cells hidx cL cR i (Nat.lt_of_succ_lt hi),
        splitListAt_getElem cells hidx cL cR (i + 1) hi]
    by_cases h1 : i + 1 < idx
    · have h1' : i < idx := by omega
      simp only [h1', h1, ↓reduceDIte]
      exact hc.adj i (lt_trans h1 hidx)
    · by_cases h2 : i + 1 = idx
      · subst h2
        have h1' : i < i + 1 := Nat.lt_succ_self i
        have hn1 : ¬ (i + 1 < i + 1) := Nat.lt_irrefl _
        simp only [h1', hn1, ↓reduceDIte, ↓reduceIte]
        rw [hcL_left]
        exact hc.adj i hidx
      · by_cases h3 : i = idx
        · subst h3
          have hn1 : ¬ (i < i) := Nat.lt_irrefl i
          have hn2 : ¬ (i + 1 < i) := by omega
          have hn3 : ¬ (i + 1 = i) := by omega
          simp only [hn1, hn2, hn3, ↓reduceDIte, ↓reduceIte]
          rw [hcL_right, hcR_left]
        · by_cases h4 : i = idx + 1
          · subst h4
            have hn1 : ¬ (idx + 1 < idx) := by omega
            have hn2 : ¬ (idx + 1 = idx) := by omega
            have hn3 : ¬ (idx + 1 + 1 < idx) := by omega
            have hn4 : ¬ (idx + 1 + 1 = idx) := by omega
            have hn5 : ¬ (idx + 1 + 1 = idx + 1) := by omega
            simp only [hn1, hn2, hn3, hn4, hn5, ↓reduceDIte, ↓reduceIte]
            rw [hcR_right]
            simpa using hc.adj idx (by omega)
          · have hn1 : ¬ (i < idx) := by omega
            have hn4 : ¬ (i + 1 < idx) := h1
            have hn6 : ¬ (i + 1 = idx + 1) := by omega
            simp only [hn1, h3, h4, hn4, h2, hn6, ↓reduceDIte, ↓reduceIte]
            have hsub : (i - 1) + 1 = (i + 1) - 1 := by omega
            simpa [hsub] using hc.adj (i - 1) (by omega)
  lt := by
    intro c hmem
    rcases mem_splitListAt hmem with rfl | rfl | hmem0
    · rw [hcL_left, hcL_right]; exact hptL
    · rw [hcR_left, hcR_right]; exact hptR
    · exact hc.lt c hmem0

lemma cellGrid_splitListAt {cells : List GroupCell} (_hc : CellsWF cells)
    {idx : ℕ} (hidx : idx < cells.length) {cL cR : GroupCell} {pt : ℝ}
    (hcL_right : cL.right = pt)
    (hcR_right : cR.right = (cells[idx]'hidx).right) :
    cellGrid (splitListAt cells idx cL cR) = insert pt (cellGrid cells) := by
  ext x
  simp only [cellGrid, cellPtsList, List.mem_toFinset, Finset.mem_insert, List.mem_cons,
    List.mem_map]
  constructor
  · rintro (rfl | ⟨c, hc_mem, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · rcases mem_splitListAt hc_mem with rfl | rfl | h0
      · exact Or.inl hcL_right
      · exact Or.inr (Or.inr ⟨cells[idx]'hidx, List.getElem_mem hidx, hcR_right.symm⟩)
      · exact Or.inr (Or.inr ⟨c, h0, rfl⟩)
  · rintro (rfl | rfl | ⟨c, h0, rfl⟩)
    · refine Or.inr ⟨cL, ?_, hcL_right⟩
      simp [splitListAt]
    · exact Or.inl rfl
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h0
      by_cases heq : i = idx
      · subst heq
        refine Or.inr ⟨cR, ?_, hcR_right⟩
        simp [splitListAt]
      · rcases lt_or_gt_of_ne heq with hlt | hgt
        · refine Or.inr ⟨cells[i]'hi, ?_, rfl⟩
          unfold splitListAt
          have htake : cells[i]'hi ∈ cells.take idx := by
            have hidx_take : i < (cells.take idx).length := by simp; omega
            have hget_take : (cells.take idx)[i]'hidx_take = cells[i]'hi := List.getElem_take
            rw [← hget_take]
            exact List.getElem_mem hidx_take
          exact List.mem_append_left _ (List.mem_append_left _ htake)
        · refine Or.inr ⟨cells[i]'hi, ?_, rfl⟩
          unfold splitListAt
          have hdrop : cells[i]'hi ∈ cells.drop (idx + 1) := by
            have hidx_drop : i - (idx + 1) < (cells.drop (idx + 1)).length := by simp; omega
            have hget_drop : (cells.drop (idx + 1))[i - (idx + 1)]'hidx_drop = cells[i]'hi := by
              rw [List.getElem_drop]; congr 1; omega
            rw [← hget_drop]
            exact List.getElem_mem hidx_drop
          exact List.mem_append_right _ hdrop

lemma splitListAt_mem_names_iff {cells : List GroupCell} {idx : ℕ} (hidx : idx < cells.length)
    {cL cR : GroupCell} {fresh : ℕ}
    (hnames : (cL.name = fresh ∧ cR.name = (cells[idx]'hidx).name) ∨
              (cL.name = (cells[idx]'hidx).name ∧ cR.name = fresh))
    (nm : ℕ) :
    nm ∈ (splitListAt cells idx cL cR).map GroupCell.name ↔
      nm = fresh ∨ nm ∈ cells.map GroupCell.name := by
  have hl := list_eq_take_singleton_drop cells hidx
  constructor
  · intro hmem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmem
    rcases mem_splitListAt hc with rfl | rfl | h0
    · rcases hnames with ⟨hL, _⟩ | ⟨hL, _⟩
      · exact Or.inl hL
      · exact Or.inr (hL ▸ List.mem_map_of_mem (List.getElem_mem hidx))
    · rcases hnames with ⟨_, hR⟩ | ⟨_, hR⟩
      · exact Or.inr (hR ▸ List.mem_map_of_mem (List.getElem_mem hidx))
      · exact Or.inl hR
    · exact Or.inr (List.mem_map_of_mem h0)
  · rintro (rfl | hmem)
    · rcases hnames with ⟨hL, _⟩ | ⟨_, hR⟩
      · rw [← hL]
        exact List.mem_map_of_mem (by simp [splitListAt])
      · rw [← hR]
        exact List.mem_map_of_mem (by simp [splitListAt])
    · conv at hmem => rw [hl]
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      simp only [splitListAt, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false]
      rcases hmem with (h1 | rfl) | h2
      · exact Or.inl (Or.inl h1)
      · rcases hnames with ⟨_, hR⟩ | ⟨hL, _⟩
        · exact Or.inl (Or.inr (Or.inr hR.symm))
        · exact Or.inl (Or.inr (Or.inl hL.symm))
      · exact Or.inr h2

lemma splitListAt_names_nodup {cells : List GroupCell} {idx : ℕ} (hidx : idx < cells.length)
    {cL cR : GroupCell} {fresh : ℕ}
    (hnodup : (cells.map GroupCell.name).Nodup)
    (hfresh : fresh ∉ cells.map GroupCell.name)
    (hnames : (cL.name = fresh ∧ cR.name = (cells[idx]'hidx).name) ∨
              (cL.name = (cells[idx]'hidx).name ∧ cR.name = fresh)) :
    ((splitListAt cells idx cL cR).map GroupCell.name).Nodup := by
  -- Use permutation with `fresh :: cells.map GroupCell.name`, which is manifestly Nodup!
  have hperm :
      ((splitListAt cells idx cL cR).map GroupCell.name).Perm
        (fresh :: cells.map GroupCell.name) := by
    have hl := congrArg (List.map GroupCell.name) (list_eq_take_singleton_drop cells hidx)
    rw [hl]
    simp only [splitListAt, List.map_append, List.map_cons, List.append_assoc,
      List.cons_append, List.nil_append]
    rcases hnames with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · rw [hL, hR]
      exact List.perm_middle
    · rw [hL, hR]
      exact (List.Perm.append_left _ (List.Perm.swap _ _ _)).trans List.perm_middle
  exact hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hfresh, hnodup⟩)

/-- Prefix conservation across a balance-preserving cell split: for every coordinate
`y ∈ cellGrid cells`, `(groupValuation cells' σ).val [0, y] = (groupValuation cells σ).val [0, y]`. -/
lemma groupValuation_split_val_Icc_zero_eq {cells : List GroupCell} (hc : CellsWF cells)
    {idx : ℕ} (hidx : idx < cells.length) {cL cR : GroupCell} {pt : ℝ}
    (hcL_left : cL.left = (cells[idx]'hidx).left) (hcL_right : cL.right = pt)
    (hcR_left : cR.left = pt) (hcR_right : cR.right = (cells[idx]'hidx).right)
    (hptL : (cells[idx]'hidx).left < pt) (hptR : pt < (cells[idx]'hidx).right)
    (hbal : cL.bal + cR.bal = (cells[idx]'hidx).bal)
    {a a' σ : ℝ} (ha0 : 0 ≤ a) (ha : a < 1 / 4) (ha'0 : 0 ≤ a') (ha' : a' < 1 / 4)
    (hσ : |σ| ≤ 1)
    (hratio : ∀ c ∈ cells, |c.bal| / c.len ≤ a)
    (hratio' : ∀ c ∈ splitListAt cells idx cL cR, |c.bal| / c.len ≤ a')
    {y : ℝ} (hy : y ∈ cellGrid cells) :
    (groupValuation (splitListAt cells idx cL cR) σ).val (Set.Icc 0 y) =
      (groupValuation cells σ).val (Set.Icc 0 y) := by
  let cells' := splitListAt cells idx cL cR
  have hc' : CellsWF cells' :=
    hc.split hidx hcL_left hcL_right hcR_left hcR_right hptL hptR
  have hσbal : σ * cL.bal + σ * cR.bal = σ * (cells[idx]'hidx).bal := by
    rw [← mul_add, hbal]
  have hsigned : cL.signedVal σ + cR.signedVal σ = (cells[idx]'hidx).signedVal σ := by
    simp only [GroupCell.signedVal, GroupCell.len, hcL_left, hcL_right, hcR_left, hcR_right]
    linarith
  rw [cellGrid, List.mem_toFinset] at hy
  obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hy
  have hk : k ≤ cells.length := by
    rw [cellPtsList_length] at hk_lt; omega
  rw [groupValuation_val_Icc_zero_pts hc ha0 ha hσ hratio k hk]
  by_cases hkle : k ≤ idx
  · have hpt_eq :
        (cellPtsList cells')[k]'(by simp [cells', splitListAt_length cells hidx]; omega) =
        (cellPtsList cells)[k]'hk_lt := by
      cases k with
      | zero => rfl
      | succ j =>
          have hj_lt : j < idx := Nat.lt_of_succ_le hkle
          have hj_c : j < cells.length := lt_trans hj_lt hidx
          have hj_c' : j < cells'.length := by
            rw [splitListAt_length cells hidx]; omega
          rw [hc'.cellPtsList_get_right j hj_c', hc.cellPtsList_get_right j hj_c]
          simp [cells', splitListAt_getElem cells hidx, hj_lt]
    rw [← hpt_eq,
        groupValuation_val_Icc_zero_pts hc' ha'0 ha' hσ hratio' k
          (by rw [splitListAt_length cells hidx]; omega),
        splitListAt_take_le cells hidx hkle cL cR]
  · have hkgt : idx + 1 ≤ k := by omega
    have hpt_eq :
        (cellPtsList cells')[k + 1]'(by simp [cells', splitListAt_length cells hidx]; omega) =
        (cellPtsList cells)[k]'hk_lt := by
      have hk_pos : 0 < k := by omega
      have hkm1_lt : k - 1 < cells.length := by omega
      have hk_c' : k < cells'.length := by
        rw [splitListAt_length cells hidx]; omega
      have h1 : (cellPtsList cells)[k]'hk_lt = (cells[k - 1]'hkm1_lt).right := by
        have hget : (cellPtsList cells)[k]'hk_lt =
            (cellPtsList cells)[(k - 1) + 1]'(by simp; omega) := by
          congr 1; omega
        rw [hget]
        exact hc.cellPtsList_get_right (k - 1) hkm1_lt
      rw [h1, hc'.cellPtsList_get_right k hk_c',
          splitListAt_getElem cells hidx cL cR k hk_c']
      have hn1 : ¬ (k < idx) := by omega
      have hn2 : ¬ (k = idx) := by omega
      by_cases h3 : k = idx + 1
      · subst h3
        have hn1' : ¬ (idx + 1 < idx) := by omega
        have hn2' : ¬ (idx + 1 = idx) := by omega
        simp only [hn1', hn2', ↓reduceDIte, ↓reduceIte]
        simpa using hcR_right
      · simp only [hn1, hn2, h3, ↓reduceDIte, ↓reduceIte]
    rw [← hpt_eq,
        groupValuation_val_Icc_zero_pts hc' ha'0 ha' hσ hratio' (k + 1)
          (by rw [splitListAt_length cells hidx]; omega),
        splitListAt_take_gt cells hidx hkgt hk cL cR,
        list_take_gt_eq cells hidx hkgt]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    linarith

/-- Cumulative value at the new split coordinate `pt` immediately after splitting `cells[idx]`. -/
lemma groupValuation_split_val_Icc_zero_pt {cells : List GroupCell} (hc : CellsWF cells)
    {idx : ℕ} (hidx : idx < cells.length) {cL cR : GroupCell} {pt : ℝ}
    (hcL_left : cL.left = (cells[idx]'hidx).left) (hcL_right : cL.right = pt)
    (hcR_left : cR.left = pt) (hcR_right : cR.right = (cells[idx]'hidx).right)
    (hptL : (cells[idx]'hidx).left < pt) (hptR : pt < (cells[idx]'hidx).right)
    {a' σ : ℝ} (ha'0 : 0 ≤ a') (ha' : a' < 1 / 4) (hσ : |σ| ≤ 1)
    (hratio' : ∀ c ∈ splitListAt cells idx cL cR, |c.bal| / c.len ≤ a') :
    (groupValuation (splitListAt cells idx cL cR) σ).val (Set.Icc 0 pt) =
      ((cells.take idx).map (fun c => c.signedVal σ)).sum + cL.signedVal σ := by
  let cells' := splitListAt cells idx cL cR
  have hc' : CellsWF cells' :=
    hc.split hidx hcL_left hcL_right hcR_left hcR_right hptL hptR
  have hidx' : idx < cells'.length := by
    rw [splitListAt_length cells hidx]; omega
  have hpt_eq : (cellPtsList cells')[idx + 1]'(by simp [cells']; omega) = pt := by
    rw [hc'.cellPtsList_get_right idx hidx',
        splitListAt_getElem cells hidx cL cR idx hidx']
    simp [hcL_right]
  rw [← hpt_eq,
      groupValuation_val_Icc_zero_pts hc' ha'0 ha' hσ hratio' (idx + 1)
        (by rw [splitListAt_length cells hidx]; omega),
      splitListAt_take_succ_idx cells hidx cL cR]
  simp

/-! ### 2. Adversary Transcript State and Well-Formedness Invariants -/

lemma ratioBound_le_succ (n t : ℕ) : ratioBound n t ≤ ratioBound n (t + 1) := by
  have hnn : 0 ≤ ratioBound n t := ratioBound_nonneg n t
  have hη : 0 < η n := η_pos n
  simp only [ratioBound_succ]
  linarith

lemma ratioBound_mono (n : ℕ) : Monotone (ratioBound n) :=
  monotone_nat_of_le_succ (ratioBound_le_succ n)

/-- Record of a cell-split balance transfer `τ` (Section 2.2, pp. 3–4, lines 115–143). -/
structure TransferRecord where
  /-- 1-based prefix-query index (`1 ≤ time ≤ Q n`) at which the split occurred. -/
  time : ℕ
  /-- 1-based group index `g` (`1 ≤ group < k n`) whose shared grid was split. -/
  group : ℕ
  /-- Cell name that retained one side and decreased its balance by `amount`. -/
  donor : ℕ
  /-- Fresh cell name assigned to the new side `J` with initial balance `amount`. -/
  recip : ℕ
  /-- Reference size/value parameter `s > 0`. -/
  sParam : ℝ
  /-- Transfer amount `h = chooseTransfer n group sParam (distanceSet X_before hs_before)`. -/
  amount : ℝ
  /-- Length `|J|` of the newly created cell bearing name `recip`. -/
  newLen : ℝ
  /-- Global grid `P` of `{0, 1}` and all query points strictly before query `time`. -/
  P_before : Finset ℝ
  /-- Shortfall set `𝓧(P_before) = gridShortfalls n P_before`. -/
  X_before : Finset ℝ
  /-- Chronological list of amounts of all transfers strictly before `τ`. -/
  hs_before : List ℝ

/-- State of a selected 5-buyer group `g` (`1 ≤ g ≤ k n`, Section 2.2, p. 3). -/
structure GroupState (n : ℕ) where
  /-- 1-based group index `g`. -/
  groupIdx : ℕ
  /-- First `+1` twin. -/
  p1 : Fin n
  /-- Second `+1` twin. -/
  p2 : Fin n
  /-- First `-1` twin. -/
  m1 : Fin n
  /-- Second `-1` twin. -/
  m2 : Fin n
  /-- Group observer (sign `0`, uniform valuation). -/
  obs : Fin n
  /-- Initial grid `G_g` at selection of group `g`. -/
  initGrid : Finset ℝ
  /-- Initial sorted cell list on `initGrid` (with balances `0` and fresh names). -/
  initCells : List GroupCell
  /-- Current sorted shared grid cells `[c_0, ..., c_{m-1}]`. -/
  cells : List GroupCell
  /-- Chronological list of transfers made in group `g`. -/
  transfers : List TransferRecord

namespace GroupState

/-- Ordered 5-element member list `[p1, p2, m1, m2, obs]` of group `grp`. -/
def memberList {n : ℕ} (grp : GroupState n) : List (Fin n) :=
  [grp.p1, grp.p2, grp.m1, grp.m2, grp.obs]

/-- 5-element `Finset` of all members `{p1, p2, m1, m2, obs}` of group `grp`. -/
def members {n : ℕ} (grp : GroupState n) : Finset (Fin n) :=
  grp.memberList.toFinset

/-- 4-element `Finset` of signed members `{p1, p2, m1, m2}` of group `grp`. -/
def signedMembers {n : ℕ} (grp : GroupState n) : Finset (Fin n) :=
  {grp.p1, grp.p2, grp.m1, grp.m2}

/-- Sign `σ ∈ {+1, -1, 0}` assigned to a member `a` of group `grp` (`0` outside `signedMembers`). -/
def memberSign {n : ℕ} (grp : GroupState n) (a : Fin n) : ℝ :=
  if a = grp.p1 ∨ a = grp.p2 then 1
  else if a = grp.m1 ∨ a = grp.m2 then -1
  else 0

/-- Current shared grid `cellGrid grp.cells` of group `grp`. -/
def grid {n : ℕ} (grp : GroupState n) : Finset ℝ :=
  cellGrid grp.cells

lemma p1_mem_members {n : ℕ} (grp : GroupState n) : grp.p1 ∈ grp.members := by
  simp [members, memberList]

lemma p2_mem_members {n : ℕ} (grp : GroupState n) : grp.p2 ∈ grp.members := by
  simp [members, memberList]

lemma m1_mem_members {n : ℕ} (grp : GroupState n) : grp.m1 ∈ grp.members := by
  simp [members, memberList]

lemma m2_mem_members {n : ℕ} (grp : GroupState n) : grp.m2 ∈ grp.members := by
  simp [members, memberList]

lemma obs_mem_members {n : ℕ} (grp : GroupState n) : grp.obs ∈ grp.members := by
  simp [members, memberList]

lemma members_card_of_nodup {n : ℕ} {grp : GroupState n} (hnd : grp.memberList.Nodup) :
    grp.members.card = 5 := by
  unfold members
  rw [List.toFinset_card_of_nodup hnd]
  rfl

lemma p1_ne_p2_of_nodup {n : ℕ} {grp : GroupState n} (hnd : grp.memberList.Nodup) :
    grp.p1 ≠ grp.p2 := by
  simp only [memberList, List.nodup_cons, List.mem_cons] at hnd
  exact fun h => hnd.1 (Or.inl h)

lemma m1_ne_m2_of_nodup {n : ℕ} {grp : GroupState n} (hnd : grp.memberList.Nodup) :
    grp.m1 ≠ grp.m2 := by
  simp only [memberList, List.nodup_cons, List.mem_cons] at hnd
  exact fun h => hnd.2.2.1 (Or.inl h)

lemma memberSign_p1 {n : ℕ} (grp : GroupState n) : grp.memberSign grp.p1 = 1 := by
  simp [memberSign]

lemma memberSign_p2 {n : ℕ} (grp : GroupState n) : grp.memberSign grp.p2 = 1 := by
  simp [memberSign]

lemma memberSign_m1_of_nodup {n : ℕ} {grp : GroupState n} (hnd : grp.memberList.Nodup) :
    grp.memberSign grp.m1 = -1 := by
  simp only [memberList, List.nodup_cons, List.mem_cons, not_or] at hnd
  have h1 : grp.m1 ≠ grp.p1 := Ne.symm hnd.1.2.1
  have h2 : grp.m1 ≠ grp.p2 := Ne.symm hnd.2.1.1
  simp [memberSign, h1, h2]

lemma memberSign_m2_of_nodup {n : ℕ} {grp : GroupState n} (hnd : grp.memberList.Nodup) :
    grp.memberSign grp.m2 = -1 := by
  simp only [memberList, List.nodup_cons, List.mem_cons, not_or] at hnd
  have h1 : grp.m2 ≠ grp.p1 := Ne.symm hnd.1.2.2.1
  have h2 : grp.m2 ≠ grp.p2 := Ne.symm hnd.2.1.2.1
  simp [memberSign, h1, h2]

lemma memberSign_obs_of_nodup {n : ℕ} {grp : GroupState n} (hnd : grp.memberList.Nodup) :
    grp.memberSign grp.obs = 0 := by
  simp only [memberList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have h1 : grp.obs ≠ grp.p1 := Ne.symm hnd.1.2.2.2
  have h2 : grp.obs ≠ grp.p2 := Ne.symm hnd.2.1.2.2
  have h3 : grp.obs ≠ grp.m1 := Ne.symm hnd.2.2.1.2
  have h4 : grp.obs ≠ grp.m2 := Ne.symm hnd.2.2.2.1
  simp [memberSign, h1, h2, h3, h4]

lemma memberSign_mem_signs {n : ℕ} (grp : GroupState n) (a : Fin n) :
    grp.memberSign a ∈ ({-1, 0, 1} : Set ℝ) := by
  unfold memberSign
  split_ifs <;> simp

lemma abs_memberSign_le_one {n : ℕ} (grp : GroupState n) (a : Fin n) :
    |grp.memberSign a| ≤ 1 :=
  abs_le_one_of_mem_signs (grp.memberSign_mem_signs a)

end GroupState

/-! #### Initial zero-balance cells of a grid `G` -/

/-- Build initial zero-balance cells for grid `G` with fresh names
`baseName, ..., baseName + numCells G - 1`. -/
def initCellsOfGrid (G : Finset ℝ) (baseName : ℕ) : List GroupCell :=
  List.ofFn fun r : Fin (numCells G) =>
    { left := cellLeft G r
      right := cellRight G r
      name := baseName + r.1
      bal := 0 }

@[simp]
lemma initCellsOfGrid_length (G : Finset ℝ) (baseName : ℕ) :
    (initCellsOfGrid G baseName).length = numCells G := by
  simp [initCellsOfGrid]

lemma cellsWF_initCellsOfGrid {G : Finset ℝ} (hG : IsGrid G) (baseName : ℕ) :
    CellsWF (initCellsOfGrid G baseName) where
  nonempty := by
    intro h
    have hpos := hG.numCells_pos
    have hlen := congrArg List.length h
    simp [initCellsOfGrid] at hlen
    omega
  first_left := by
    intro h0
    simp only [initCellsOfGrid, List.getElem_ofFn, cellLeft]
    exact hG.gridPts_zero
  last_right := by
    intro hlast
    simp only [initCellsOfGrid, List.length_ofFn, List.getElem_ofFn, cellRight]
    have htwo := hG.two_le_card
    have hidx : (numCells G - 1) + 1 = G.card - 1 := by
      unfold numCells; omega
    have hget :
        (gridPts G)[(numCells G - 1) + 1]'(by rw [gridPts_length]; unfold numCells at *; omega) =
        (gridPts G)[G.card - 1]'(by rw [gridPts_length]; omega) := by
      congr 1
    rw [hget]
    exact hG.gridPts_last
  adj := by
    intro i hi
    simp only [initCellsOfGrid, List.getElem_ofFn, cellRight, cellLeft]
  lt := by
    intro c hmem
    simp only [initCellsOfGrid, List.mem_ofFn] at hmem
    obtain ⟨r, rfl⟩ := hmem
    exact cellLeft_lt_cellRight G r

lemma cellGrid_initCellsOfGrid {G : Finset ℝ} (hG : IsGrid G) (baseName : ℕ) :
    cellGrid (initCellsOfGrid G baseName) = G := by
  ext x
  simp only [cellGrid, cellPtsList, initCellsOfGrid, List.mem_toFinset, List.mem_cons,
    List.mem_map, List.mem_ofFn]
  rw [← mem_gridPts]
  constructor
  · rintro (rfl | ⟨_, ⟨r, rfl⟩, rfl⟩)
    · rw [← hG.gridPts_zero]
      exact List.getElem_mem _
    · exact mem_gridPts.mpr (cellRight_mem G r)
  · intro hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    cases j with
    | zero =>
        exact Or.inl hG.gridPts_zero
    | succ r =>
        right
        have hr : r < numCells G := by
          rw [gridPts_length] at hj
          unfold numCells
          omega
        exact ⟨_, ⟨⟨r, hr⟩, rfl⟩, rfl⟩

lemma initCellsOfGrid_names_nodup (G : Finset ℝ) (baseName : ℕ) :
    ((initCellsOfGrid G baseName).map GroupCell.name).Nodup := by
  have hmap : (initCellsOfGrid G baseName).map GroupCell.name =
      List.ofFn (fun r : Fin (numCells G) => baseName + r.1) := by
    simp [initCellsOfGrid, Function.comp_def]
  rw [hmap, List.nodup_ofFn]
  intro r₁ r₂ heq
  ext
  dsimp at heq
  omega

lemma initCellsOfGrid_name_bounds {G : Finset ℝ} {baseName : ℕ} {c : GroupCell}
    (hc : c ∈ initCellsOfGrid G baseName) :
    baseName ≤ c.name ∧ c.name < baseName + numCells G := by
  simp only [initCellsOfGrid, List.mem_ofFn] at hc
  obtain ⟨r, rfl⟩ := hc
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left r.2 _⟩

lemma initCellsOfGrid_bal_zero {G : Finset ℝ} {baseName : ℕ} {c : GroupCell}
    (hc : c ∈ initCellsOfGrid G baseName) : c.bal = 0 := by
  simp only [initCellsOfGrid, List.mem_ofFn] at hc
  obtain ⟨_, rfl⟩ := hc
  rfl

lemma initCellsOfGrid_bal_sum_zero (G : Finset ℝ) (baseName : ℕ) :
    ((initCellsOfGrid G baseName).map GroupCell.bal).sum = 0 := by
  rw [← sum_fin_eq_list_map_sum]
  simp [initCellsOfGrid]

lemma groupValuation_of_bal_zero {cells : List GroupCell} (hc : CellsWF cells)
    (hzero : ∀ c ∈ cells, c.bal = 0) (σ : ℝ) :
    groupValuation cells σ = uniformValuation := by
  rw [groupValuation_eq_piecewiseConst hc σ]
  have hd : groupDensity cells (cellGrid cells) σ = fun _ => 1 := by
    ext r
    have hr := hc.r_lt_length r
    simp only [groupDensity, hr, ↓reduceDIte, GroupCell.density]
    rw [hzero _ (List.getElem_mem hr)]
    simp
  rw [hd]
  exact piecewiseConstValuation_const_one (cellGrid cells) hc.isGrid

/-! #### Full adversary state `AdvState` and group lookup -/

/-- Recursive index lookup of the group containing buyer `a`, if any. -/
def findGroupIdx? {n : ℕ} : List (GroupState n) → Fin n → Option ℕ
  | [], _ => none
  | grp :: rest, a =>
      if a ∈ grp.members then some 0
      else (findGroupIdx? rest a).map Nat.succ

lemma findGroupIdx?_eq_none_iff {n : ℕ} :
    ∀ (groups : List (GroupState n)) (a : Fin n),
      findGroupIdx? groups a = none ↔ ∀ grp ∈ groups, a ∉ grp.members
  | [], _ => by simp [findGroupIdx?]
  | grp :: rest, a => by
      simp only [findGroupIdx?, List.mem_cons, forall_eq_or_imp]
      split_ifs with ha
      · simp [ha]
      · simp [ha, findGroupIdx?_eq_none_iff rest a]

lemma findGroupIdx?_eq_some_iff {n : ℕ} {groups : List (GroupState n)}
    (hdisj : ∀ (i j : ℕ) (hi : i < groups.length) (hj : j < groups.length),
      i ≠ j → Disjoint (groups[i]'hi).members (groups[j]'hj).members)
    (a : Fin n) (idx : ℕ) :
    findGroupIdx? groups a = some idx ↔
      ∃ hidx : idx < groups.length, a ∈ (groups[idx]'hidx).members := by
  induction groups generalizing idx with
  | nil =>
      simp [findGroupIdx?]
  | cons grp rest ih =>
      have hdisj_rest : ∀ (i j : ℕ) (hi : i < rest.length) (hj : j < rest.length),
          i ≠ j → Disjoint (rest[i]'hi).members (rest[j]'hj).members := by
        intro i j hi hj hne
        exact hdisj (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega)
      simp only [findGroupIdx?]
      split_ifs with ha
      · constructor
        · intro heq
          injection heq with h0
          subst h0
          exact ⟨Nat.zero_lt_succ _, ha⟩
        · rintro ⟨hidx, hmem⟩
          cases idx with
          | zero => rfl
          | succ j =>
              have hj : j < rest.length := Nat.lt_of_succ_lt_succ hidx
              have hd := hdisj 0 (j + 1) (Nat.zero_lt_succ _) hidx (by omega)
              exact absurd hmem (Finset.disjoint_left.mp hd ha)
      · cases idx with
        | zero =>
            simp [ha]
        | succ j =>
            simp only [Option.map_eq_some_iff, Nat.succ.injEq, exists_eq_right,
              ih hdisj_rest j]
            constructor
            · rintro ⟨hj, hmem⟩
              exact ⟨Nat.succ_lt_succ hj, hmem⟩
            · rintro ⟨hidx, hmem⟩
              exact ⟨Nat.lt_of_succ_lt_succ hidx, hmem⟩

lemma findGroupIdx?_set {n : ℕ} :
    ∀ (groups : List (GroupState n)) (idx : ℕ) (grp' : GroupState n)
      (hidx : idx < groups.length) (_hmem : grp'.members = (groups[idx]'hidx).members)
      (a : Fin n),
      findGroupIdx? (groups.set idx grp') a = findGroupIdx? groups a
  | [], _, _, hidx, _, _ => absurd hidx (Nat.not_lt_zero _)
  | grp :: rest, 0, grp', _, hmem, a => by
      simp only [List.set_cons_zero, findGroupIdx?]
      rw [hmem]
      rfl
  | grp :: rest, idx + 1, grp', hidx, hmem, a => by
      simp only [List.set_cons_succ, findGroupIdx?]
      rw [findGroupIdx?_set rest idx grp' (Nat.lt_of_succ_lt_succ hidx) hmem a]

lemma findGroupIdx?_append_of_some {n : ℕ} :
    ∀ (groups : List (GroupState n)) (newGrp : GroupState n) (a : Fin n) (idx : ℕ),
      findGroupIdx? groups a = some idx →
      findGroupIdx? (groups ++ [newGrp]) a = some idx
  | [], _, _, _, h => by simp [findGroupIdx?] at h
  | grp :: rest, newGrp, a, idx, h => by
      simp only [List.cons_append, findGroupIdx?] at h ⊢
      split_ifs at h ⊢ with ha
      · exact h
      · simp only [Option.map_eq_some_iff] at h ⊢
        obtain ⟨j, hj, rfl⟩ := h
        exact ⟨j, findGroupIdx?_append_of_some rest newGrp a j hj, rfl⟩

lemma findGroupIdx?_append_of_none {n : ℕ} :
    ∀ (groups : List (GroupState n)) (newGrp : GroupState n) (a : Fin n),
      findGroupIdx? groups a = none →
      findGroupIdx? (groups ++ [newGrp]) a =
        if a ∈ newGrp.members then some groups.length else none
  | [], newGrp, a, _ => by
      simp [findGroupIdx?]
  | grp :: rest, newGrp, a, h => by
      simp only [List.cons_append, findGroupIdx?] at h ⊢
      by_cases ha : a ∈ grp.members
      · simp [ha] at h
      · simp only [ha, ↓reduceIte, Option.map_eq_none_iff] at h ⊢
        rw [findGroupIdx?_append_of_none rest newGrp a h]
        split_ifs <;> simp

/-- Complete adversary state across `stepCount` prefix queries (`0 ≤ stepCount ≤ Q n`,
Section 2.2, pp. 2–4). -/
structure AdvState (n : ℕ) where
  /-- Number of prefix queries processed so far (`0 ≤ stepCount ≤ Q n`). -/
  stepCount : ℕ
  /-- Global grid `P` of `{0, 1}` and all query points across all buyers so far. -/
  allGrid : Finset ℝ
  /-- Block grids `P_g` (`blockGrid 0 = {0, 1}`, and `blockGrid g = allGrid` at `g * k^2`). -/
  blockGrid : ℕ → Finset ℝ
  /-- Query points of each buyer `a` accumulated so far. -/
  buyerPoints : Fin n → Finset ℝ
  /-- Prefix-query counts per buyer in the current unfinished block (reset to `0` at selection). -/
  blockCounts : Fin n → ℕ
  /-- Buyers not yet selected into any group. -/
  unselected : Finset (Fin n)
  /-- Selected 5-buyer groups `[group_1, ..., group_m]` (`m = stepCount / k^2`). -/
  groups : List (GroupState n)
  /-- Global counter for fresh persistent cell names. -/
  nextName : ℕ
  /-- Chronological list of all split/transfer events across all groups so far. -/
  transfers : List TransferRecord

namespace AdvState

/-- Number of selected groups so far (`groups.length = stepCount / k^2`). -/
def numSelectedGroups {n : ℕ} (st : AdvState n) : ℕ :=
  st.groups.length

/-- The set `U` of uniform buyers: unselected buyers together with the observer of every selected
group (Section 2.2, p. 3, line 106). -/
def uniformBuyers {n : ℕ} (st : AdvState n) : Finset (Fin n) :=
  st.unselected ∪ (st.groups.map GroupState.obs).toFinset

end AdvState

/-- Initial adversary state before any prefix queries (`stepCount = 0`). -/
def initAdvState (n : ℕ) : AdvState n where
  stepCount := 0
  allGrid := {(0 : ℝ), 1}
  blockGrid := fun _ => {(0 : ℝ), 1}
  buyerPoints := fun _ => ∅
  blockCounts := fun _ => 0
  unselected := Finset.univ
  groups := []
  nextName := 0
  transfers := []

/-- Well-formedness invariants of a single selected group `grp` within `AdvState n`. -/
structure GroupState.WF {n : ℕ} (stepCount nextName : ℕ) (blockGrid : ℕ → Finset ℝ)
    (buyerPoints : Fin n → Finset ℝ) (grp : GroupState n) : Prop where
  members_nodup : grp.memberList.Nodup
  initGrid_isGrid : IsGrid grp.initGrid
  blockGrid_prev_subset_initGrid : blockGrid (grp.groupIdx - 1) ⊆ grp.initGrid
  initGrid_sdiff_card_le : (grp.initGrid \ blockGrid (grp.groupIdx - 1)).card ≤ k n
  initGrid_subset_blockGrid : grp.initGrid ⊆ blockGrid grp.groupIdx
  initCells_wf : CellsWF grp.initCells
  initCells_grid : cellGrid grp.initCells = grp.initGrid
  initCells_bal_zero : ∀ c ∈ grp.initCells, c.bal = 0
  initCells_names_nodup : (grp.initCells.map GroupCell.name).Nodup
  cells_wf : CellsWF grp.cells
  initGrid_subset_grid : grp.initGrid ⊆ grp.grid
  member_points_subset_grid : ∀ a ∈ grp.members, buyerPoints a ⊆ grp.grid
  cells_names_nodup : (grp.cells.map GroupCell.name).Nodup
  cells_names_lt : ∀ c ∈ grp.cells, c.name < nextName
  init_names_persist : ∀ c ∈ grp.initCells, c.name ∈ grp.cells.map GroupCell.name
  bal_sum_zero : (grp.cells.map GroupCell.bal).sum = 0
  bal_ratio_le : ∀ c ∈ grp.cells, |c.bal| / c.len ≤ ratioBound n stepCount
  transfers_names_persist : ∀ τ ∈ grp.transfers,
    τ.group = grp.groupIdx ∧ τ.donor ≠ τ.recip ∧
    τ.donor ∈ grp.cells.map GroupCell.name ∧ τ.recip ∈ grp.cells.map GroupCell.name
  len_linear : ∀ f : ℕ → ℝ,
    (grp.cells.map (fun c => f c.name * c.len)).sum =
      (grp.initCells.map (fun c => f c.name * c.len)).sum +
      (grp.transfers.map (fun τ => (f τ.recip - f τ.donor) * τ.newLen)).sum
  bal_linear : ∀ f : ℕ → ℝ,
    (grp.cells.map (fun c => f c.name * c.bal)).sum =
      (grp.transfers.map (fun τ => (f τ.recip - f τ.donor) * τ.amount)).sum

/-- Complete well-formedness invariants of `st : AdvState n` across `0 ≤ st.stepCount ≤ Q n`. -/
structure AdvState.WF {n : ℕ} (st : AdvState n) : Prop where
  hn : 10 ≤ n
  stepCount_le_Q : st.stepCount ≤ Q n
  allGrid_isGrid : IsGrid st.allGrid
  allGrid_card_le : st.allGrid.card ≤ st.stepCount + 2
  blockGrid_zero : st.blockGrid 0 = {(0 : ℝ), 1}
  blockGrid_isGrid : ∀ g : ℕ, IsGrid (st.blockGrid g)
  blockGrid_mono : ∀ g : ℕ, 1 ≤ g → g ≤ st.groups.length →
    st.blockGrid (g - 1) ⊆ st.blockGrid g
  blockGrid_subset_allGrid : ∀ g : ℕ, g ≤ st.groups.length →
    st.blockGrid g ⊆ st.allGrid
  buyerPoints_subset_allGrid : ∀ i : Fin n, st.buyerPoints i ⊆ st.allGrid
  groups_length : st.groups.length = st.stepCount / (k n) ^ 2
  sum_blockCounts : (∑ i : Fin n, st.blockCounts i) = st.stepCount % (k n) ^ 2
  sdiff_buyerPoints_card_le : ∀ i : Fin n,
    (st.buyerPoints i \ st.blockGrid st.groups.length).card ≤ st.blockCounts i
  groups_idx : ∀ (i : ℕ) (hi : i < st.groups.length), (st.groups[i]'hi).groupIdx = i + 1
  groups_wf : ∀ grp ∈ st.groups,
    grp.WF st.stepCount st.nextName st.blockGrid st.buyerPoints
  groups_grid_subset_allGrid : ∀ grp ∈ st.groups, grp.grid ⊆ st.allGrid
  groups_disjoint : ∀ (i j : ℕ) (hi : i < st.groups.length) (hj : j < st.groups.length),
    i ≠ j → Disjoint (st.groups[i]'hi).members (st.groups[j]'hj).members
  groups_names_disjoint : ∀ (i j : ℕ) (hi : i < st.groups.length) (hj : j < st.groups.length),
    i ≠ j →
    Disjoint ((st.groups[i]'hi).cells.map GroupCell.name).toFinset
             ((st.groups[j]'hj).cells.map GroupCell.name).toFinset
  unselected_disjoint : ∀ grp ∈ st.groups, Disjoint st.unselected grp.members
  buyers_cover : ∀ a : Fin n, a ∈ st.unselected ∨ ∃ grp ∈ st.groups, a ∈ grp.members
  group_transfers_eq_filter : ∀ grp ∈ st.groups,
    grp.transfers = st.transfers.filter (fun τ => τ.group = grp.groupIdx)
  transfers_length_le : st.transfers.length ≤ st.stepCount
  transfers_time_sorted : (st.transfers.map TransferRecord.time).SortedLT
  transfers_recip_nodup : (st.transfers.map TransferRecord.recip).Nodup
  transfers_spec : ∀ (idx : ℕ) (hidx : idx < st.transfers.length),
    let τ := st.transfers[idx]'hidx
    1 ≤ τ.time ∧ τ.time ≤ st.stepCount ∧
    1 ≤ τ.group ∧ τ.group ≤ st.groups.length ∧
    τ.group * (k n) ^ 2 < τ.time ∧
    τ.recip < st.nextName ∧
    IsGrid τ.P_before ∧
    τ.P_before ⊆ st.allGrid ∧
    τ.P_before.card ≤ τ.time + 1 ∧
    (∀ i : ℕ, i * (k n) ^ 2 < τ.time → st.blockGrid i ⊆ τ.P_before) ∧
    τ.X_before = gridShortfalls n τ.P_before ∧
    τ.hs_before = (st.transfers.take idx).map TransferRecord.amount ∧
    0 < τ.sParam ∧
    τ.amount = chooseTransfer n τ.group τ.sParam (distanceSet τ.X_before τ.hs_before) ∧
    0 < τ.newLen ∧
    τ.newLen ≤ (1 + η n) * τ.sParam ∧
    τ.newLen ≤ 2 * τ.amount / α n τ.group

lemma initAdvState_wf {n : ℕ} (hn : 10 ≤ n) : (initAdvState n).WF where
  hn := hn
  stepCount_le_Q := Nat.zero_le _
  allGrid_isGrid := isGrid_pair
  allGrid_card_le := (Finset.card_pair (by norm_num)).le
  blockGrid_zero := rfl
  blockGrid_isGrid := fun _ => isGrid_pair
  blockGrid_mono := by intro g hg1 hg0; simp [initAdvState] at hg0; omega
  blockGrid_subset_allGrid := fun _ _ => Finset.Subset.refl _
  buyerPoints_subset_allGrid := fun _ => Finset.empty_subset _
  groups_length := by simp [initAdvState]
  sum_blockCounts := by simp [initAdvState]
  sdiff_buyerPoints_card_le := by simp [initAdvState]
  groups_idx := by intro i hi; simp [initAdvState] at hi
  groups_wf := by intro grp hmem; simp [initAdvState] at hmem
  groups_grid_subset_allGrid := by intro grp hmem; simp [initAdvState] at hmem
  groups_disjoint := by intro i _ hi; simp [initAdvState] at hi
  groups_names_disjoint := by intro i _ hi; simp [initAdvState] at hi
  unselected_disjoint := by intro grp hmem; simp [initAdvState] at hmem
  buyers_cover := fun a => Or.inl (Finset.mem_univ a)
  group_transfers_eq_filter := by intro grp hmem; simp [initAdvState] at hmem
  transfers_length_le := le_rfl
  transfers_time_sorted := List.sortedLT_iff_pairwise.mpr List.Pairwise.nil
  transfers_recip_nodup := by simp [initAdvState]
  transfers_spec := by intro idx hidx; simp [initAdvState] at hidx

/-! #### Derived Structural Consequences of `AdvState.WF` -/

namespace AdvState.WF

lemma numSelectedGroups_eq {n : ℕ} {st : AdvState n} (hst : st.WF) :
    st.numSelectedGroups = st.stepCount / (k n) ^ 2 :=
  hst.groups_length

lemma numSelectedGroups_le_k {n : ℕ} {st : AdvState n} (hst : st.WF) :
    st.numSelectedGroups ≤ k n := by
  rw [hst.numSelectedGroups_eq]
  have hQ : st.stepCount ≤ (k n) ^ 2 * k n := by
    rw [Nat.mul_comm, ← Q_eq_k_mul_k_sq]; exact hst.stepCount_le_Q
  have hk2_pos : 0 < (k n) ^ 2 := Nat.pow_pos (k_pos hst.hn)
  exact (Nat.div_le_iff_le_mul_add_pred hk2_pos).mpr (by omega)

lemma buyerPoints_subset_cake {n : ℕ} {st : AdvState n} (hst : st.WF) (i : Fin n) :
    ∀ x ∈ st.buyerPoints i, x ∈ Cake :=
  fun x hx => hst.allGrid_isGrid.subset_cake x (hst.buyerPoints_subset_allGrid i hx)

lemma card_gridShortfalls_allGrid_le {n : ℕ} {st : AdvState n} (hst : st.WF) :
    (gridShortfalls n st.allGrid).card ≤ 2 ^ (Q n + 1) := by
  calc
    (gridShortfalls n st.allGrid).card
        ≤ 2 ^ (st.allGrid.card - 1) := card_gridShortfalls_le n st.allGrid
    _ ≤ 2 ^ (Q n + 1) := by
          apply Nat.pow_le_pow_right (by decide)
          have h1 := hst.allGrid_card_le
          have h2 := hst.stepCount_le_Q
          omega

lemma unselected_card {n : ℕ} {st : AdvState n} (hst : st.WF) :
    st.unselected.card = n - 5 * st.groups.length := by
  let S : Finset (Fin n) :=
    (Finset.range st.groups.length).biUnion fun i =>
      if hi : i < st.groups.length then (st.groups[i]'hi).members else ∅
  have hS_card : S.card = 5 * st.groups.length := by
    rw [Finset.card_biUnion]
    · have hsum :
          (∑ i ∈ Finset.range st.groups.length,
            (if hi : i < st.groups.length then (st.groups[i]'hi).members else ∅).card) =
          ∑ _i ∈ Finset.range st.groups.length, 5 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hlt : i < st.groups.length := Finset.mem_range.mp hi
        simp only [hlt, ↓reduceDIte]
        exact GroupState.members_card_of_nodup
          (hst.groups_wf _ (List.getElem_mem hlt)).members_nodup
      rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    · intro i hi j hj hne
      have hi' : i < st.groups.length := Finset.mem_range.mp hi
      have hj' : j < st.groups.length := Finset.mem_range.mp hj
      dsimp only [Function.onFun]
      simp only [hi', hj', ↓reduceDIte]
      exact hst.groups_disjoint i j hi' hj' hne
  have hdisj : Disjoint st.unselected S := by
    rw [Finset.disjoint_left]
    intro a ha hS
    rw [Finset.mem_biUnion] at hS
    obtain ⟨i, hi, hmem⟩ := hS
    have hi' : i < st.groups.length := Finset.mem_range.mp hi
    simp only [hi', ↓reduceDIte] at hmem
    exact Finset.disjoint_left.mp (hst.unselected_disjoint _ (List.getElem_mem hi')) ha hmem
  have hunion : st.unselected ∪ S = Finset.univ := by
    ext a
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases hst.buyers_cover a with ha | ⟨grp, hgrp, hmem⟩
    · exact Or.inl ha
    · right
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgrp
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
      change a ∈ (if h : i < st.groups.length then (st.groups[i]'h).members else ∅)
      simp only [hi, ↓reduceDIte]
      exact hmem
  have htot : st.unselected.card + S.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega

lemma obs_list_nodup {n : ℕ} {st : AdvState n} (hst : st.WF) :
    (st.groups.map GroupState.obs).Nodup := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro i j hij hj
  rw [List.length_map] at hj
  have hi : i < st.groups.length := lt_trans hij hj
  simp only [List.getElem?_eq_getElem (by simp [hi] : i < (st.groups.map GroupState.obs).length),
             List.getElem?_eq_getElem (by simp [hj] : j < (st.groups.map GroupState.obs).length),
             List.getElem_map, ne_eq, Option.some.injEq]
  intro heq
  have hd := hst.groups_disjoint i j hi hj (ne_of_lt hij)
  have h1 : (st.groups[i]'hi).obs ∈ (st.groups[i]'hi).members := GroupState.obs_mem_members _
  have h2 : (st.groups[i]'hi).obs ∈ (st.groups[j]'hj).members := by
    rw [heq]; exact GroupState.obs_mem_members _
  exact Finset.disjoint_left.mp hd h1 h2

lemma uniformBuyers_card {n : ℕ} {st : AdvState n} (hst : st.WF) :
    st.uniformBuyers.card = n - 4 * st.groups.length := by
  unfold AdvState.uniformBuyers
  have hdisj : Disjoint st.unselected (st.groups.map GroupState.obs).toFinset := by
    rw [Finset.disjoint_left]
    intro a ha hobs
    rw [List.mem_toFinset, List.mem_map] at hobs
    obtain ⟨grp, hgrp, rfl⟩ := hobs
    exact Finset.disjoint_left.mp (hst.unselected_disjoint grp hgrp) ha grp.obs_mem_members
  rw [Finset.card_union_of_disjoint hdisj, hst.unselected_card,
      List.toFinset_card_of_nodup hst.obs_list_nodup, List.length_map]
  have hle : st.groups.length ≤ k n := hst.numSelectedGroups_le_k
  have h10 : 10 * k n ≤ n := ten_mul_k_le n
  omega

/-- Every transfer `τ ∈ st.transfers` occurs strictly before group `k n` is selected,
so `1 ≤ τ.group < k n` (in particular, group `k n` makes zero transfers). -/
lemma transfer_group_lt_k {n : ℕ} {st : AdvState n} (hst : st.WF) {τ : TransferRecord}
    (hτ : τ ∈ st.transfers) :
    1 ≤ τ.group ∧ τ.group < k n := by
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hτ
  have hspec := hst.transfers_spec idx hidx
  have htime_le : (st.transfers[idx]'hidx).time ≤ k n * (k n) ^ 2 := by
    rw [← Q_eq_k_mul_k_sq]
    exact hspec.2.1.trans hst.stepCount_le_Q
  have hgt : (st.transfers[idx]'hidx).group * (k n) ^ 2 < k n * (k n) ^ 2 :=
    lt_of_lt_of_le hspec.2.2.2.2.1 htime_le
  have hk2_pos : 0 < (k n) ^ 2 := Nat.pow_pos (k_pos hst.hn)
  exact ⟨hspec.2.2.1, (Nat.mul_lt_mul_right hk2_pos).mp hgt⟩

lemma transfer_amount_pos {n : ℕ} {st : AdvState n} (hst : st.WF) {τ : TransferRecord}
    (hτ : τ ∈ st.transfers) :
    0 < τ.amount := by
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hτ
  have hspec := hst.transfers_spec idx hidx
  rw [hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  exact chooseTransfer_pos hst.hn _ hspec.2.2.2.2.2.2.2.2.2.2.2.2.1 _

lemma transfer_X_before_card_le {n : ℕ} {st : AdvState n} (hst : st.WF)
    (idx : ℕ) (hidx : idx < st.transfers.length) :
    (st.transfers[idx]'hidx).X_before.card ≤ 2 ^ (Q n + 1) := by
  have hspec := hst.transfers_spec idx hidx
  rw [hspec.2.2.2.2.2.2.2.2.2.2.1]
  calc
    (gridShortfalls n (st.transfers[idx]'hidx).P_before).card
        ≤ 2 ^ ((st.transfers[idx]'hidx).P_before.card - 1) :=
          card_gridShortfalls_le n _
    _ ≤ 2 ^ (Q n + 1) := by
          apply Nat.pow_le_pow_right (by decide)
          have hcard := hspec.2.2.2.2.2.2.2.2.1
          have htime := hspec.2.1
          have hQ := hst.stepCount_le_Q
          omega

lemma transfer_distanceSet_card_lt_M {n : ℕ} {st : AdvState n} (hst : st.WF)
    (idx : ℕ) (hidx : idx < st.transfers.length) :
    (distanceSet (st.transfers[idx]'hidx).X_before
      (st.transfers[idx]'hidx).hs_before).card < M n := by
  have hX := hst.transfer_X_before_card_le idx hidx
  have hspec := hst.transfers_spec idx hidx
  have hhs : (st.transfers[idx]'hidx).hs_before.length ≤ Q n := by
    rw [hspec.2.2.2.2.2.2.2.2.2.2.2.1, List.length_map, List.length_take]
    have hlen := hst.transfers_length_le.trans hst.stepCount_le_Q
    omega
  exact distanceSet_card_lt_M hX hhs

/-- Global transfer separation (`> D n`, Section 2.2, p. 4, line 140): any two transfers at
distinct indices `i < j` differ by a factor strictly greater than `D n`. -/
lemma transfer_ratio_gt_D {n : ℕ} {st : AdvState n} (hst : st.WF)
    {i j : ℕ} (hij : i < j) (hj : j < st.transfers.length) :
    D n < (st.transfers[j]'hj).amount / (st.transfers[i]'(lt_trans hij hj)).amount ∨
      D n < (st.transfers[i]'(lt_trans hij hj)).amount / (st.transfers[j]'hj).amount := by
  have hi : i < st.transfers.length := lt_trans hij hj
  have hspec_j := hst.transfers_spec j hj
  have hX := hst.transfer_X_before_card_le j hj
  have hhs_eq := hspec_j.2.2.2.2.2.2.2.2.2.2.2.1
  have hhs_len : (st.transfers[j]'hj).hs_before.length ≤ Q n := by
    rw [hhs_eq, List.length_map, List.length_take]
    have hlen := hst.transfers_length_le.trans hst.stepCount_le_Q
    omega
  have hmem : (st.transfers[i]'hi).amount ∈ (st.transfers[j]'hj).hs_before := by
    rw [hhs_eq]
    refine List.mem_map_of_mem ?_
    have hidx_take : i < (st.transfers.take j).length := by simp; omega
    have hget_take : (st.transfers.take j)[i]'hidx_take = st.transfers[i]'hi := List.getElem_take
    rw [← hget_take]
    exact List.getElem_mem hidx_take
  have hpos_i : 0 < (st.transfers[i]'hi).amount :=
    hst.transfer_amount_pos (List.getElem_mem hi)
  rw [hspec_j.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  exact earlier_transfer_ratio_gt_D hst.hn (st.transfers[j]'hj).group
    hspec_j.2.2.2.2.2.2.2.2.2.2.2.2.1 hX hhs_len hmem hpos_i

/-- Same-group transfer separation (`> R n g`, Section 2.2, p. 4, line 140): any two transfers
at distinct indices `i < j` with `(st.transfers[j]).group = g` differ by a factor strictly greater
than `R n g`. -/
lemma transfer_ratio_gt_R {n : ℕ} {st : AdvState n} (hst : st.WF)
    {i j : ℕ} (hij : i < j) (hj : j < st.transfers.length) :
    R n (st.transfers[j]'hj).group <
        (st.transfers[j]'hj).amount / (st.transfers[i]'(lt_trans hij hj)).amount ∨
      R n (st.transfers[j]'hj).group <
        (st.transfers[i]'(lt_trans hij hj)).amount / (st.transfers[j]'hj).amount := by
  have hi : i < st.transfers.length := lt_trans hij hj
  have hspec_j := hst.transfers_spec j hj
  have hX := hst.transfer_X_before_card_le j hj
  have hhs_eq := hspec_j.2.2.2.2.2.2.2.2.2.2.2.1
  have hhs_len : (st.transfers[j]'hj).hs_before.length ≤ Q n := by
    rw [hhs_eq, List.length_map, List.length_take]
    have hlen := hst.transfers_length_le.trans hst.stepCount_le_Q
    omega
  have hmem : (st.transfers[i]'hi).amount ∈ (st.transfers[j]'hj).hs_before := by
    rw [hhs_eq]
    refine List.mem_map_of_mem ?_
    have hidx_take : i < (st.transfers.take j).length := by simp; omega
    have hget_take : (st.transfers.take j)[i]'hidx_take = st.transfers[i]'hi := List.getElem_take
    rw [← hget_take]
    exact List.getElem_mem hidx_take
  have hpos_i : 0 < (st.transfers[i]'hi).amount :=
    hst.transfer_amount_pos (List.getElem_mem hi)
  rw [hspec_j.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  exact earlier_transfer_ratio_gt_R hst.hn (st.transfers[j]'hj).group
    hspec_j.2.2.2.2.2.2.2.2.2.2.2.2.1 hX hhs_len hmem hpos_i

lemma obs_mem_uniformBuyers {n : ℕ} {st : AdvState n} (_hst : st.WF)
    {grp : GroupState n} (hgrp : grp ∈ st.groups) :
    grp.obs ∈ st.uniformBuyers :=
  Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hgrp))

lemma unselected_subset_uniformBuyers {n : ℕ} {st : AdvState n} (_hst : st.WF) :
    st.unselected ⊆ st.uniformBuyers :=
  Finset.subset_union_left

lemma six_mul_k_le_uniformBuyers_card {n : ℕ} {st : AdvState n} (hst : st.WF) :
    6 * k n ≤ st.uniformBuyers.card := by
  rw [hst.uniformBuyers_card]
  have hlen : st.groups.length ≤ k n := hst.numSelectedGroups_le_k
  have h10 : 10 * k n ≤ n := by
    unfold k
    exact Nat.mul_div_le n 10
  omega

lemma two_le_uniformBuyers_card {n : ℕ} {st : AdvState n} (hst : st.WF) :
    2 ≤ st.uniformBuyers.card := by
  have h1 : 1 ≤ k n := k_pos hst.hn
  have h6 := hst.six_mul_k_le_uniformBuyers_card
  omega

/-- Every transfer `τ = st.transfers[idx]` in a group `τ.group ≥ grp.groupIdx` occurs strictly
after block `grp.groupIdx`, so `grp.initGrid ⊆ st.blockGrid grp.groupIdx ⊆ τ.P_before` and
`gridShortfalls n grp.initGrid ⊆ τ.X_before` (Section 2.4, p. 5). -/
lemma initGrid_shortfalls_subset_transfer_X_before {n : ℕ} {st : AdvState n} (hst : st.WF)
    {grp : GroupState n} (hgrp : grp ∈ st.groups)
    {idx : ℕ} (hidx : idx < st.transfers.length)
    (hle : grp.groupIdx ≤ (st.transfers[idx]'hidx).group) :
    grp.initGrid ⊆ (st.transfers[idx]'hidx).P_before ∧
    gridShortfalls n grp.initGrid ⊆ (st.transfers[idx]'hidx).X_before := by
  have hwf := hst.groups_wf grp hgrp
  have hs := hst.transfers_spec idx hidx
  have htime : grp.groupIdx * (k n) ^ 2 < (st.transfers[idx]'hidx).time :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hs.2.2.2.2.1
  have hsub : grp.initGrid ⊆ (st.transfers[idx]'hidx).P_before :=
    hwf.initGrid_subset_blockGrid.trans (hs.2.2.2.2.2.2.2.2.2.1 grp.groupIdx htime)
  refine ⟨hsub, ?_⟩
  rw [hs.2.2.2.2.2.2.2.2.2.2.1]
  exact gridShortfalls_mono n hsub

lemma initGrid_shortfalls_subset_group_transfer_X_before {n : ℕ} {st : AdvState n} (hst : st.WF)
    {grp : GroupState n} (hgrp : grp ∈ st.groups)
    {τ : TransferRecord} (hτ : τ ∈ grp.transfers) :
    grp.initGrid ⊆ τ.P_before ∧ gridShortfalls n grp.initGrid ⊆ τ.X_before := by
  have hmem_all : τ ∈ st.transfers := by
    rw [hst.group_transfers_eq_filter grp hgrp] at hτ
    exact (List.mem_filter.mp hτ).1
  have hgrp_eq : τ.group = grp.groupIdx := ((hst.groups_wf grp hgrp).transfers_names_persist τ hτ).1
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem_all
  exact hst.initGrid_shortfalls_subset_transfer_X_before hgrp hidx (by omega)

end AdvState.WF

lemma GroupState.WF.p1_ne_p2 {n : ℕ} {stepCount nextName : ℕ}
    {blockGrid : ℕ → Finset ℝ} {buyerPoints : Fin n → Finset ℝ} {grp : GroupState n}
    (hwf : grp.WF stepCount nextName blockGrid buyerPoints) :
    grp.p1 ≠ grp.p2 := by
  have h := hwf.members_nodup
  unfold GroupState.memberList at h
  exact fun heq => (List.nodup_cons.mp h).1 (heq ▸ List.mem_cons_self)

lemma GroupState.WF.m1_ne_m2 {n : ℕ} {stepCount nextName : ℕ}
    {blockGrid : ℕ → Finset ℝ} {buyerPoints : Fin n → Finset ℝ} {grp : GroupState n}
    (hwf : grp.WF stepCount nextName blockGrid buyerPoints) :
    grp.m1 ≠ grp.m2 := by
  have h := hwf.members_nodup
  unfold GroupState.memberList at h
  have h2 := (List.nodup_cons.mp (List.nodup_cons.mp h).2).2
  exact fun heq => (List.nodup_cons.mp h2).1 (heq ▸ List.mem_cons_self)

/-! ### 3. Adversary Step (`advStep`), `realizeProfile`, and Lemma 2.3 (`lb:real`) -/

/-- Valuation profile realized by adversary state `st` (Section 2.2, Lemma 2.3, p. 4):
* For a member `i` of a selected group `grp`, piecewise constant density `1 + σ_i * β(C) / |C|`
  on `grp`'s shared cell grid (which equals `uniformValuation` when `i = grp.obs`, `σ_i = 0`).
* For an unselected buyer `i`, `uniformValuation`. -/
def realizeProfile {n : ℕ} (st : AdvState n) (i : Fin n) : CakeValuation :=
  match findGroupIdx? st.groups i with
  | none => uniformValuation
  | some idx =>
      if hidx : idx < st.groups.length then
        let grp := st.groups[idx]'hidx
        groupValuation grp.cells (grp.memberSign i)
      else
        uniformValuation

lemma realizeProfile_of_findGroupIdx?_none {n : ℕ} {st : AdvState n} {i : Fin n}
    (h : findGroupIdx? st.groups i = none) :
    realizeProfile st i = uniformValuation := by
  simp [realizeProfile, h]

lemma realizeProfile_of_findGroupIdx?_some {n : ℕ} {st : AdvState n} {i : Fin n}
    {idx : ℕ} (h : findGroupIdx? st.groups i = some idx) (hidx : idx < st.groups.length) :
    realizeProfile st i =
      groupValuation (st.groups[idx]'hidx).cells ((st.groups[idx]'hidx).memberSign i) := by
  simp [realizeProfile, h, hidx]

lemma realizeProfile_of_mem_group {n : ℕ} {st : AdvState n} (hst : st.WF)
    {grp : GroupState n} (hgrp : grp ∈ st.groups) {i : Fin n} (hi : i ∈ grp.members) :
    realizeProfile st i = groupValuation grp.cells (grp.memberSign i) := by
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hgrp
  have hfind : findGroupIdx? st.groups i = some idx :=
    (findGroupIdx?_eq_some_iff hst.groups_disjoint i idx).mpr ⟨hidx, hi⟩
  exact realizeProfile_of_findGroupIdx?_some hfind hidx

lemma realizeProfile_unselected {n : ℕ} {st : AdvState n} (hst : st.WF)
    {i : Fin n} (hi : i ∈ st.unselected) :
    realizeProfile st i = uniformValuation := by
  apply realizeProfile_of_findGroupIdx?_none
  rw [findGroupIdx?_eq_none_iff]
  intro grp hgrp hmem
  exact Finset.disjoint_left.mp (hst.unselected_disjoint grp hgrp) hi hmem

lemma realizeProfile_obs {n : ℕ} {st : AdvState n} (hst : st.WF)
    {grp : GroupState n} (hgrp : grp ∈ st.groups) :
    realizeProfile st grp.obs = uniformValuation := by
  rw [realizeProfile_of_mem_group hst hgrp grp.obs_mem_members]
  have hnd := (hst.groups_wf grp hgrp).members_nodup
  rw [GroupState.memberSign_obs_of_nodup hnd]
  exact groupValuation_zero_eq_uniform grp.cells

lemma realizeProfile_uniformBuyers {n : ℕ} {st : AdvState n} (hst : st.WF)
    {u : Fin n} (hu : u ∈ st.uniformBuyers) :
    realizeProfile st u = uniformValuation := by
  rcases Finset.mem_union.mp hu with hunsel | hobs
  · exact realizeProfile_unselected hst hunsel
  · rw [List.mem_toFinset, List.mem_map] at hobs
    obtain ⟨grp, hgrp, rfl⟩ := hobs
    exact realizeProfile_obs hst hgrp

lemma realizeProfile_p1_eq_p2 {n : ℕ} {st : AdvState n} (hst : st.WF)
    {grp : GroupState n} (hgrp : grp ∈ st.groups) :
    realizeProfile st grp.p1 = realizeProfile st grp.p2 := by
  rw [realizeProfile_of_mem_group hst hgrp grp.p1_mem_members,
      realizeProfile_of_mem_group hst hgrp grp.p2_mem_members,
      grp.memberSign_p1, grp.memberSign_p2]

lemma realizeProfile_m1_eq_m2 {n : ℕ} {st : AdvState n} (hst : st.WF)
    {grp : GroupState n} (hgrp : grp ∈ st.groups) :
    realizeProfile st grp.m1 = realizeProfile st grp.m2 := by
  have hnd := (hst.groups_wf grp hgrp).members_nodup
  rw [realizeProfile_of_mem_group hst hgrp grp.m1_mem_members,
      realizeProfile_of_mem_group hst hgrp grp.m2_mem_members,
      GroupState.memberSign_m1_of_nodup hnd,
      GroupState.memberSign_m2_of_nodup hnd]

/-- **Lemma 2.3 (Part 1, `lb:real`, p. 4)**: Every buyer's valuation in `realizeProfile st` is
realized by normalized, strictly positive piecewise constant densities. -/
theorem realizeProfile_isNormalizedPosPiecewiseConst {n : ℕ} {st : AdvState n} (hst : st.WF)
    (i : Fin n) :
    IsNormalizedPosPiecewiseConst (realizeProfile st i) := by
  rcases hst.buyers_cover i with hunsel | ⟨grp, hgrp, hmem⟩
  · rw [realizeProfile_unselected hst hunsel]
    exact isNormalizedPosPiecewiseConst_uniformValuation
  · rw [realizeProfile_of_mem_group hst hgrp hmem]
    have hwf := hst.groups_wf grp hgrp
    exact groupValuation_isNormalizedPosPiecewiseConst hwf.cells_wf
      (ratioBound_nonneg n st.stepCount)
      (ratioBound_lt_one_div_four n hst.stepCount_le_Q)
      (grp.abs_memberSign_le_one i)
      hwf.bal_ratio_le
      hwf.bal_sum_zero

lemma realizeProfile_isPosPiecewiseConst {n : ℕ} {st : AdvState n} (hst : st.WF)
    (i : Fin n) :
    IsPosPiecewiseConst (realizeProfile st i) :=
  (realizeProfile_isNormalizedPosPiecewiseConst hst i).isPosPiecewiseConst

lemma realizeProfile_val_cake {n : ℕ} {st : AdvState n} (hst : st.WF) (i : Fin n) :
    (realizeProfile st i).val Cake = 1 := by
  obtain ⟨P, hP, d, hd_pos, hsum, heq⟩ := realizeProfile_isNormalizedPosPiecewiseConst hst i
  rw [heq]
  exact piecewiseConstValuation_val_cake_eq_one P hP d (fun r => (hd_pos r).le) hsum

/-! #### Group-level preservation helpers (`mono_step` and `of_split`) -/

lemma GroupState.WF.mono_step {n : ℕ} {stepCount nextName nextName' : ℕ}
    {blockGrid blockGrid' : ℕ → Finset ℝ} {buyerPoints buyerPoints' : Fin n → Finset ℝ}
    {grp : GroupState n}
    (hwf : grp.WF stepCount nextName blockGrid buyerPoints)
    (hnext : nextName ≤ nextName')
    (hbg : blockGrid' = blockGrid)
    (hpts : ∀ a ∈ grp.members, buyerPoints' a ⊆ grp.grid) :
    grp.WF (stepCount + 1) nextName' blockGrid' buyerPoints' where
  members_nodup := hwf.members_nodup
  initGrid_isGrid := hwf.initGrid_isGrid
  blockGrid_prev_subset_initGrid := hbg ▸ hwf.blockGrid_prev_subset_initGrid
  initGrid_sdiff_card_le := hbg ▸ hwf.initGrid_sdiff_card_le
  initGrid_subset_blockGrid := hbg ▸ hwf.initGrid_subset_blockGrid
  initCells_wf := hwf.initCells_wf
  initCells_grid := hwf.initCells_grid
  initCells_bal_zero := hwf.initCells_bal_zero
  initCells_names_nodup := hwf.initCells_names_nodup
  cells_wf := hwf.cells_wf
  initGrid_subset_grid := hwf.initGrid_subset_grid
  member_points_subset_grid := hpts
  cells_names_nodup := hwf.cells_names_nodup
  cells_names_lt := fun c hc => lt_of_lt_of_le (hwf.cells_names_lt c hc) hnext
  init_names_persist := hwf.init_names_persist
  bal_sum_zero := hwf.bal_sum_zero
  bal_ratio_le := fun c hc =>
    (hwf.bal_ratio_le c hc).trans (ratioBound_le_succ n stepCount)
  transfers_names_persist := hwf.transfers_names_persist
  len_linear := hwf.len_linear
  bal_linear := hwf.bal_linear

lemma GroupState.WF.of_split {n : ℕ} {stepCount nextName : ℕ}
    {blockGrid : ℕ → Finset ℝ} {buyerPoints : Fin n → Finset ℝ}
    {grp : GroupState n}
    (hwf : grp.WF stepCount nextName blockGrid buyerPoints)
    {a : Fin n} (ha : a ∈ grp.members)
    {idx : ℕ} (hidx : idx < grp.cells.length)
    {pt : ℝ} {cL cR : GroupCell} {τ : TransferRecord}
    (hcL_left : cL.left = (grp.cells[idx]'hidx).left) (hcL_right : cL.right = pt)
    (hcR_left : cR.left = pt) (hcR_right : cR.right = (grp.cells[idx]'hidx).right)
    (hptL : (grp.cells[idx]'hidx).left < pt) (hptR : pt < (grp.cells[idx]'hidx).right)
    (hτ_grp : τ.group = grp.groupIdx)
    (hτ_donor : τ.donor = (grp.cells[idx]'hidx).name)
    (hτ_recip : τ.recip = nextName)
    (hsides :
      (cL.name = nextName ∧ cL.bal = τ.amount ∧ cL.len = τ.newLen ∧
       cR.name = (grp.cells[idx]'hidx).name ∧ cR.bal = (grp.cells[idx]'hidx).bal - τ.amount) ∨
      (cL.name = (grp.cells[idx]'hidx).name ∧ cL.bal = (grp.cells[idx]'hidx).bal - τ.amount ∧
       cR.name = nextName ∧ cR.bal = τ.amount ∧ cR.len = τ.newLen))
    (hratioL : |cL.bal| / cL.len ≤ ratioBound n (stepCount + 1))
    (hratioR : |cR.bal| / cR.len ≤ ratioBound n (stepCount + 1)) :
    ({ grp with
        cells := splitListAt grp.cells idx cL cR
        transfers := grp.transfers ++ [τ] }).WF
      (stepCount + 1) (nextName + 1) blockGrid
      (Function.update buyerPoints a (insert pt (buyerPoints a))) := by
  let cells' := splitListAt grp.cells idx cL cR
  have hc' : CellsWF cells' :=
    hwf.cells_wf.split hidx hcL_left hcL_right hcR_left hcR_right hptL hptR
  have hgrid' : cellGrid cells' = insert pt grp.grid :=
    cellGrid_splitListAt hwf.cells_wf hidx hcL_right hcR_right
  have hnames : (cL.name = nextName ∧ cR.name = (grp.cells[idx]'hidx).name) ∨
      (cL.name = (grp.cells[idx]'hidx).name ∧ cR.name = nextName) := by
    rcases hsides with ⟨h1, _, _, h2, _⟩ | ⟨h1, _, h2, _, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have hfresh : nextName ∉ grp.cells.map GroupCell.name := by
    intro hmem
    obtain ⟨c, hc, hnm⟩ := List.mem_map.mp hmem
    exact Nat.lt_irrefl nextName (hnm ▸ hwf.cells_names_lt c hc)
  have hold_lt : (grp.cells[idx]'hidx).name < nextName :=
    hwf.cells_names_lt _ (List.getElem_mem hidx)
  have hlen_sum : cL.len + cR.len = (grp.cells[idx]'hidx).len := by
    simp only [GroupCell.len, hcL_left, hcL_right, hcR_left, hcR_right]
    ring
  have hbal_sum_pair : cL.bal + cR.bal = (grp.cells[idx]'hidx).bal := by
    rcases hsides with ⟨_, hbL, _, _, hbR⟩ | ⟨_, hbL, _, hbR, _⟩ <;> linarith
  refine
    { members_nodup := hwf.members_nodup
      initGrid_isGrid := hwf.initGrid_isGrid
      blockGrid_prev_subset_initGrid := hwf.blockGrid_prev_subset_initGrid
      initGrid_sdiff_card_le := hwf.initGrid_sdiff_card_le
      initGrid_subset_blockGrid := hwf.initGrid_subset_blockGrid
      initCells_wf := hwf.initCells_wf
      initCells_grid := hwf.initCells_grid
      initCells_bal_zero := hwf.initCells_bal_zero
      initCells_names_nodup := hwf.initCells_names_nodup
      cells_wf := hc'
      initGrid_subset_grid := by
        change grp.initGrid ⊆ cellGrid cells'
        rw [hgrid']
        exact hwf.initGrid_subset_grid.trans (Finset.subset_insert _ _)
      member_points_subset_grid := by
        intro m hm
        change Function.update buyerPoints a (insert pt (buyerPoints a)) m ⊆ cellGrid cells'
        rw [hgrid']
        by_cases hma : m = a
        · subst hma
          rw [Function.update_self]
          exact Finset.insert_subset_insert pt (hwf.member_points_subset_grid m hm)
        · rw [Function.update_of_ne hma]
          exact (hwf.member_points_subset_grid m hm).trans (Finset.subset_insert _ _)
      cells_names_nodup :=
        splitListAt_names_nodup hidx hwf.cells_names_nodup hfresh hnames
      cells_names_lt := by
        intro c hc
        rcases mem_splitListAt hc with rfl | rfl | hc0
        · rcases hnames with ⟨hL, _⟩ | ⟨hL, _⟩ <;> omega
        · rcases hnames with ⟨_, hR⟩ | ⟨_, hR⟩ <;> omega
        · exact lt_trans (hwf.cells_names_lt c hc0) (Nat.lt_succ_self _)
      init_names_persist := by
        intro c hc
        rw [splitListAt_mem_names_iff hidx hnames]
        exact Or.inr (hwf.init_names_persist c hc)
      bal_sum_zero := by
        rw [splitListAt_map_sum grp.cells hidx cL cR GroupCell.bal, hwf.bal_sum_zero]
        linarith
      bal_ratio_le := by
        intro c hc
        rcases mem_splitListAt hc with rfl | rfl | hc0
        · exact hratioL
        · exact hratioR
        · exact (hwf.bal_ratio_le c hc0).trans (ratioBound_le_succ n stepCount)
      transfers_names_persist := by
        intro τ' hτ'
        simp only [List.mem_append, List.mem_singleton] at hτ'
        rcases hτ' with hold | rfl
        · obtain ⟨hg, hne, hd, hr⟩ := hwf.transfers_names_persist τ' hold
          refine ⟨hg, hne, ?_, ?_⟩
          · rw [splitListAt_mem_names_iff hidx hnames]; exact Or.inr hd
          · rw [splitListAt_mem_names_iff hidx hnames]; exact Or.inr hr
        · refine ⟨hτ_grp, ?_, ?_, ?_⟩
          · rw [hτ_donor, hτ_recip]; exact ne_of_lt hold_lt
          · rw [splitListAt_mem_names_iff hidx hnames, hτ_donor]
            exact Or.inr (List.mem_map_of_mem (List.getElem_mem hidx))
          · rw [splitListAt_mem_names_iff hidx hnames, hτ_recip]
            exact Or.inl rfl
      len_linear := by
        intro f
        rw [splitListAt_map_sum grp.cells hidx cL cR (fun c => f c.name * c.len),
            hwf.len_linear f, List.map_append, List.sum_append]
        simp only [List.map_singleton, List.sum_singleton]
        rcases hsides with ⟨hnL, _, hlL, hnR, _⟩ | ⟨hnL, _, hnR, _, hlR⟩
        · have hlR : cR.len = (grp.cells[idx]'hidx).len - τ.newLen := by linarith
          rw [hnL, hlL, hnR, hlR, hτ_donor, hτ_recip]
          ring
        · have hlL : cL.len = (grp.cells[idx]'hidx).len - τ.newLen := by linarith
          rw [hnL, hlL, hnR, hlR, hτ_donor, hτ_recip]
          ring
      bal_linear := by
        intro f
        rw [splitListAt_map_sum grp.cells hidx cL cR (fun c => f c.name * c.bal),
            hwf.bal_linear f, List.map_append, List.sum_append]
        simp only [List.map_singleton, List.sum_singleton]
        rcases hsides with ⟨hnL, hbL, _, hnR, hbR⟩ | ⟨hnL, hbL, hnR, hbR, _⟩
        · rw [hnL, hbL, hnR, hbR, hτ_donor, hτ_recip]
          ring
        · rw [hnL, hbL, hnR, hbR, hτ_donor, hτ_recip]
          ring }

/-! #### Group Evaluation and Inversion Step Functions -/

/-- Cumulative signed cell value `∑_{j < k} (|C_j| + σ β(C_j))` on `cells`. -/
def cumSignedVal (cells : List GroupCell) (σ : ℝ) (k : ℕ) : ℝ :=
  ((cells.take k).map (fun c => c.signedVal σ)).sum

private lemma exists_interval_of_endpoints (f : ℕ → ℝ) :
    ∀ (m : ℕ) {target : ℝ},
      f 0 ≤ target → target ≤ f m → (∀ k ≤ m, f k ≠ target) →
      ∃ idx, idx < m ∧ f idx < target ∧ target < f (idx + 1)
  | 0, _, h0, hm, hne => absurd (le_antisymm h0 hm) (hne 0 le_rfl)
  | m + 1, target, h0, hm1, hne => by
      by_cases hle : target ≤ f m
      · obtain ⟨idx, hidx, h1, h2⟩ :=
          exists_interval_of_endpoints f m h0 hle (fun k hk => hne k (Nat.le_succ_of_le hk))
        exact ⟨idx, Nat.lt_succ_of_lt hidx, h1, h2⟩
      · push Not at hle
        have hlt1 : target < f (m + 1) :=
          lt_of_le_of_ne hm1 (Ne.symm (hne (m + 1) le_rfl))
        exact ⟨m, Nat.lt_succ_self m, hle, hlt1⟩

/-- Split `grp.cells[idx]` at interior evaluation coordinate `x`, given precomputed
`X_before` and avoidance set `F`. -/
def groupEvalSplitAt {n : ℕ} (g time nextName : ℕ)
    (P_before X_before F : Finset ℝ) (hs_before : List ℝ)
    (grp : GroupState n) (idx : ℕ) (hidx : idx < grp.cells.length) (σ x : ℝ) :
    GroupState n × ℕ × Option TransferRecord × ℝ :=
  let c := grp.cells[idx]'hidx
  let sL := x - c.left
  let sR := c.right - x
  if sL ≤ sR then
    let s := sL
    let h := chooseTransfer n g s F
    let cL : GroupCell := { left := c.left, right := x, name := nextName, bal := h }
    let cR : GroupCell := { left := x, right := c.right, name := c.name, bal := c.bal - h }
    let τ : TransferRecord :=
      { time := time, group := g, donor := c.name, recip := nextName,
        sParam := s, amount := h, newLen := s,
        P_before := P_before, X_before := X_before, hs_before := hs_before }
    let cells' := splitListAt grp.cells idx cL cR
    let grp' := { grp with cells := cells', transfers := grp.transfers ++ [τ] }
    (grp', nextName + 1, some τ, (groupValuation cells' σ).val (Set.Icc 0 x))
  else
    let s := sR
    let h := chooseTransfer n g s F
    let cL : GroupCell := { left := c.left, right := x, name := c.name, bal := c.bal - h }
    let cR : GroupCell := { left := x, right := c.right, name := nextName, bal := h }
    let τ : TransferRecord :=
      { time := time, group := g, donor := c.name, recip := nextName,
        sParam := s, amount := h, newLen := s,
        P_before := P_before, X_before := X_before, hs_before := hs_before }
    let cells' := splitListAt grp.cells idx cL cR
    let grp' := { grp with cells := cells', transfers := grp.transfers ++ [τ] }
    (grp', nextName + 1, some τ, (groupValuation cells' σ).val (Set.Icc 0 x))

/-- Process an evaluation prefix query `eval a x` for a member `a` of selected group `grp`
with sign `σ` (Section 2.2, p. 3, lines 115–120). -/
def groupEvalStep {n : ℕ} (g time nextName : ℕ) (P_before : Finset ℝ) (hs_before : List ℝ)
    (grp : GroupState n) (σ x : ℝ) :
    GroupState n × ℕ × Option TransferRecord × ℝ :=
  if _hx : x ∈ grp.grid then
    (grp, nextName, none, (groupValuation grp.cells σ).val (Set.Icc 0 x))
  else if hex : ∃ idx, ∃ hidx : idx < grp.cells.length,
      (grp.cells[idx]'hidx).left < x ∧ x < (grp.cells[idx]'hidx).right then
    let X_before := gridShortfalls n P_before
    groupEvalSplitAt g time nextName P_before X_before (distanceSet X_before hs_before) hs_before
      grp (Nat.find hex) (Nat.find_spec hex).choose σ x
  else
    (grp, nextName, none, (groupValuation grp.cells σ).val (Set.Icc 0 x))

/-- Split `grp.cells[idx]` at interior cumulative inversion target `target`, given precomputed
`X_before` and avoidance set `F`. -/
def groupInvSplitAt {n : ℕ} (g time nextName : ℕ)
    (P_before X_before F : Finset ℝ) (hs_before : List ℝ)
    (grp : GroupState n) (idx : ℕ) (hidx : idx < grp.cells.length) (σ target : ℝ) :
    GroupState n × ℕ × Option TransferRecord × ℝ :=
  let c := grp.cells[idx]'hidx
  let sL := target - cumSignedVal grp.cells σ idx
  let sR := cumSignedVal grp.cells σ (idx + 1) - target
  if sL ≤ sR then
    let s := sL
    let h := chooseTransfer n g s F
    let newLen := s - σ * h
    let pt := c.left + newLen
    let cL : GroupCell := { left := c.left, right := pt, name := nextName, bal := h }
    let cR : GroupCell := { left := pt, right := c.right, name := c.name, bal := c.bal - h }
    let τ : TransferRecord :=
      { time := time, group := g, donor := c.name, recip := nextName,
        sParam := s, amount := h, newLen := newLen,
        P_before := P_before, X_before := X_before, hs_before := hs_before }
    let cells' := splitListAt grp.cells idx cL cR
    let grp' := { grp with cells := cells', transfers := grp.transfers ++ [τ] }
    (grp', nextName + 1, some τ, pt)
  else
    let s := sR
    let h := chooseTransfer n g s F
    let newLen := s - σ * h
    let pt := c.right - newLen
    let cL : GroupCell := { left := c.left, right := pt, name := c.name, bal := c.bal - h }
    let cR : GroupCell := { left := pt, right := c.right, name := nextName, bal := h }
    let τ : TransferRecord :=
      { time := time, group := g, donor := c.name, recip := nextName,
        sParam := s, amount := h, newLen := newLen,
        P_before := P_before, X_before := X_before, hs_before := hs_before }
    let cells' := splitListAt grp.cells idx cL cR
    let grp' := { grp with cells := cells', transfers := grp.transfers ++ [τ] }
    (grp', nextName + 1, some τ, pt)

/-- Process an inversion prefix query `inv a target` for a member `a` of selected group `grp`
with sign `σ` (Section 2.2, p. 3, lines 117–120). -/
def groupInvStep {n : ℕ} (g time nextName : ℕ) (P_before : Finset ℝ) (hs_before : List ℝ)
    (grp : GroupState n) (σ target : ℝ) :
    GroupState n × ℕ × Option TransferRecord × ℝ :=
  if hgrid : ∃ k, k ≤ grp.cells.length ∧ cumSignedVal grp.cells σ k = target then
    let k := Nat.find hgrid
    let hk : k ≤ grp.cells.length := (Nat.find_spec hgrid).1
    let pt := (cellPtsList grp.cells)[k]'(by simp; omega)
    (grp, nextName, none, pt)
  else if hex : ∃ idx, idx < grp.cells.length ∧
      cumSignedVal grp.cells σ idx < target ∧
      target < cumSignedVal grp.cells σ (idx + 1) then
    let X_before := gridShortfalls n P_before
    groupInvSplitAt g time nextName P_before X_before (distanceSet X_before hs_before) hs_before
      grp (Nat.find hex) (Nat.find_spec hex).1 σ target
  else
    (grp, nextName, none, 0)

/-- Common outcome specification shared by `groupEvalStep` and `groupInvStep`. -/
structure GroupStepOutcome {n : ℕ} (stepCount nextName : ℕ)
    (blockGrid : ℕ → Finset ℝ) (buyerPoints : Fin n → Finset ℝ)
    (P_before : Finset ℝ) (hs_before : List ℝ)
    (grp : GroupState n) (a : Fin n)
    (grp' : GroupState n) (nextName' : ℕ) (optTau : Option TransferRecord)
    (pt : ℝ) : Prop where
  groupIdx_eq : grp'.groupIdx = grp.groupIdx
  members_eq : grp'.p1 = grp.p1 ∧ grp'.p2 = grp.p2 ∧ grp'.m1 = grp.m1 ∧
    grp'.m2 = grp.m2 ∧ grp'.obs = grp.obs
  wf' : grp'.WF (stepCount + 1) nextName' blockGrid
    (Function.update buyerPoints a (insert pt (buyerPoints a)))
  pt_mem_grid : pt ∈ grp'.grid
  grid_subset : grp'.grid ⊆ insert pt grp.grid
  prefix_conserve : ∀ σ' : ℝ, |σ'| ≤ 1 → ∀ y ∈ grp.grid,
    (groupValuation grp'.cells σ').val (Set.Icc 0 y) =
      (groupValuation grp.cells σ').val (Set.Icc 0 y)
  tau_spec :
    (optTau = none ∧ nextName' = nextName ∧ grp'.transfers = grp.transfers ∧
      grp'.cells = grp.cells) ∨
    (∃ τ : TransferRecord,
      optTau = some τ ∧
      nextName' = nextName + 1 ∧
      grp'.transfers = grp.transfers ++ [τ] ∧
      (∀ nm ∈ grp'.cells.map GroupCell.name,
        nm = nextName ∨ nm ∈ grp.cells.map GroupCell.name) ∧
      τ.time = stepCount + 1 ∧
      τ.group = grp.groupIdx ∧
      τ.recip = nextName ∧
      τ.P_before = P_before ∧
      τ.X_before = gridShortfalls n P_before ∧
      τ.hs_before = hs_before ∧
      0 < τ.sParam ∧
      τ.amount = chooseTransfer n grp.groupIdx τ.sParam
        (distanceSet τ.X_before τ.hs_before) ∧
      0 < τ.newLen ∧
      τ.newLen ≤ (1 + η n) * τ.sParam ∧
      τ.newLen ≤ 2 * τ.amount / α n grp.groupIdx)

lemma GroupStepOutcome.memberList_eq {n : ℕ} {stepCount nextName : ℕ}
    {blockGrid : ℕ → Finset ℝ} {buyerPoints : Fin n → Finset ℝ}
    {P_before : Finset ℝ} {hs_before : List ℝ}
    {grp : GroupState n} {a : Fin n}
    {grp' : GroupState n} {nextName' : ℕ} {optTau : Option TransferRecord} {pt : ℝ}
    (ho : GroupStepOutcome stepCount nextName blockGrid buyerPoints P_before hs_before
      grp a grp' nextName' optTau pt) :
    grp'.memberList = grp.memberList := by
  rcases ho.members_eq with ⟨h1, h2, h3, h4, h5⟩
  simp [GroupState.memberList, h1, h2, h3, h4, h5]

lemma GroupStepOutcome.members_finset_eq {n : ℕ} {stepCount nextName : ℕ}
    {blockGrid : ℕ → Finset ℝ} {buyerPoints : Fin n → Finset ℝ}
    {P_before : Finset ℝ} {hs_before : List ℝ}
    {grp : GroupState n} {a : Fin n}
    {grp' : GroupState n} {nextName' : ℕ} {optTau : Option TransferRecord} {pt : ℝ}
    (ho : GroupStepOutcome stepCount nextName blockGrid buyerPoints P_before hs_before
      grp a grp' nextName' optTau pt) :
    grp'.members = grp.members := by
  unfold GroupState.members
  rw [ho.memberList_eq]

lemma GroupStepOutcome.memberSign_eq {n : ℕ} {stepCount nextName : ℕ}
    {blockGrid : ℕ → Finset ℝ} {buyerPoints : Fin n → Finset ℝ}
    {P_before : Finset ℝ} {hs_before : List ℝ}
    {grp : GroupState n} {a : Fin n}
    {grp' : GroupState n} {nextName' : ℕ} {optTau : Option TransferRecord} {pt : ℝ}
    (ho : GroupStepOutcome stepCount nextName blockGrid buyerPoints P_before hs_before
      grp a grp' nextName' optTau pt) (b : Fin n) :
    grp'.memberSign b = grp.memberSign b := by
  rcases ho.members_eq with ⟨h1, h2, h3, h4, _⟩
  simp [GroupState.memberSign, h1, h2, h3, h4]

private lemma groupEvalSplitAt_spec {n : ℕ} (hn : 10 ≤ n) {stepCount nextName : ℕ}
    (hlt : stepCount < Q n)
    {blockGrid : ℕ → Finset ℝ} {buyerPoints : Fin n → Finset ℝ}
    {P_before X_before F : Finset ℝ} {hs_before : List ℝ}
    (hX_eq : X_before = gridShortfalls n P_before)
    (hF_eq : F = distanceSet X_before hs_before)
    (hF_lt : F.card < M n)
    {grp : GroupState n} (hgk : grp.groupIdx ≤ k n)
    (hwf : grp.WF stepCount nextName blockGrid buyerPoints)
    {a : Fin n} (ha : a ∈ grp.members)
    (idx : ℕ) (hidx : idx < grp.cells.length)
    {x : ℝ} (hxL : (grp.cells[idx]'hidx).left < x) (hxR : x < (grp.cells[idx]'hidx).right) :
    let res := groupEvalSplitAt grp.groupIdx (stepCount + 1) nextName P_before X_before F hs_before
      grp idx hidx (grp.memberSign a) x
    GroupStepOutcome stepCount nextName blockGrid buyerPoints P_before hs_before
      grp a res.1 res.2.1 res.2.2.1 x ∧
    res.2.2.2 = (groupValuation res.1.cells (grp.memberSign a)).val (Set.Icc 0 x) := by
  have ha0 : 0 ≤ ratioBound n stepCount := ratioBound_nonneg n stepCount
  have ha_lt : ratioBound n stepCount < 1 / 4 :=
    ratioBound_lt_one_div_four n (le_of_lt hlt)
  have ha'0 : 0 ≤ ratioBound n (stepCount + 1) := ratioBound_nonneg n (stepCount + 1)
  have ha'_lt : ratioBound n (stepCount + 1) < 1 / 4 :=
    ratioBound_lt_one_div_four n hlt
  have hη0 : 0 < η n := η_pos n
  have hη64 : η n ≤ 1 / 64 := η_le_one_div_64 hn
  let c := grp.cells[idx]'hidx
  have hd_pos : 0 < c.len := hwf.cells_wf.getElem_len_pos idx hidx
  have hc_ratio : |c.bal| / c.len ≤ ratioBound n stepCount :=
    hwf.bal_ratio_le c (List.getElem_mem hidx)
  have hsL_pos : 0 < x - c.left := sub_pos.mpr hxL
  have hsR_pos : 0 < c.right - x := sub_pos.mpr hxR
  have hs_sum : (x - c.left) + (c.right - x) = c.len := by simp [GroupCell.len]
  dsimp only
  unfold groupEvalSplitAt
  dsimp only
  split_ifs with hle
  · let s := x - c.left
    have hs_pos : 0 < s := hsL_pos
    have hs_half : s ≤ c.len / 2 := by
      have hle' : x - c.left ≤ c.right - x := hle
      dsimp only [s]
      linarith
    let h := chooseTransfer n grp.groupIdx s F
    have hh0 := chooseTransfer_pos hn grp.groupIdx hs_pos F
    have hh_lt := chooseTransfer_lt_η_mul hn grp.groupIdx hs_pos hF_lt
    have heval := eval_split_step hd_pos ha0 ha_lt hη0 hη64 hc_ratio hs_pos hs_half hh0 hh_lt
    let cL : GroupCell := { left := c.left, right := x, name := nextName, bal := h }
    let cR : GroupCell := { left := x, right := c.right, name := c.name, bal := c.bal - h }
    let τ : TransferRecord :=
      { time := stepCount + 1, group := grp.groupIdx, donor := c.name, recip := nextName,
        sParam := s, amount := h, newLen := s,
        P_before := P_before, X_before := X_before, hs_before := hs_before }
    have hcL_len : cL.len = s := rfl
    have hcR_len : cR.len = c.len - s := by dsimp only [cR, s, GroupCell.len]; ring
    have hratioL : |cL.bal| / cL.len ≤ ratioBound n (stepCount + 1) := heval.2.2.1
    have hratioR : |cR.bal| / cR.len ≤ ratioBound n (stepCount + 1) := by
      simpa [cR, hcR_len] using heval.2.2.2.2
    have hwf' := hwf.of_split ha hidx (pt := x) (cL := cL) (cR := cR) (τ := τ)
      rfl rfl rfl rfl hxL hxR rfl rfl rfl (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
      hratioL hratioR
    have hgrid' : cellGrid (splitListAt grp.cells idx cL cR) = insert x grp.grid :=
      cellGrid_splitListAt hwf.cells_wf hidx rfl rfl
    have hnewLen_le : s ≤ (1 + η n) * s := by nlinarith
    refine ⟨?_, rfl⟩
    exact
      { groupIdx_eq := rfl
        members_eq := ⟨rfl, rfl, rfl, rfl, rfl⟩
        wf' := hwf'
        pt_mem_grid := by
          change x ∈ cellGrid (splitListAt grp.cells idx cL cR)
          rw [hgrid']; exact Finset.mem_insert_self _ _
        grid_subset := by
          change cellGrid (splitListAt grp.cells idx cL cR) ⊆ insert x grp.grid
          rw [hgrid']
        prefix_conserve := fun σ' hσ' y hy =>
          groupValuation_split_val_Icc_zero_eq hwf.cells_wf hidx (cL := cL) (cR := cR) (pt := x)
            rfl rfl rfl rfl hxL hxR (by dsimp only [cL, cR]; ring)
            ha0 ha_lt ha'0 ha'_lt hσ' hwf.bal_ratio_le hwf'.bal_ratio_le hy
        tau_spec := Or.inr ⟨τ, rfl, rfl, rfl,
          fun nm hnm =>
            (splitListAt_mem_names_iff hidx (cL := cL) (cR := cR) (fresh := nextName)
              (Or.inl ⟨rfl, rfl⟩) nm).mp hnm,
          rfl, rfl, rfl, rfl, hX_eq, rfl, hs_pos,
          congrArg (chooseTransfer n grp.groupIdx s) hF_eq,
          hs_pos, hnewLen_le,
          cell_len_le_two_mul_chooseTransfer_div_α (n := n) hn hgk hs_pos hF_lt hnewLen_le⟩ }
  · let s := c.right - x
    have hs_pos : 0 < s := hsR_pos
    have hs_half : s ≤ c.len / 2 := by
      have hgt' : c.right - x < x - c.left := lt_of_not_ge hle
      dsimp only [s]
      linarith
    let h := chooseTransfer n grp.groupIdx s F
    have hh0 := chooseTransfer_pos hn grp.groupIdx hs_pos F
    have hh_lt := chooseTransfer_lt_η_mul hn grp.groupIdx hs_pos hF_lt
    have heval := eval_split_step hd_pos ha0 ha_lt hη0 hη64 hc_ratio hs_pos hs_half hh0 hh_lt
    let cL : GroupCell := { left := c.left, right := x, name := c.name, bal := c.bal - h }
    let cR : GroupCell := { left := x, right := c.right, name := nextName, bal := h }
    let τ : TransferRecord :=
      { time := stepCount + 1, group := grp.groupIdx, donor := c.name, recip := nextName,
        sParam := s, amount := h, newLen := s,
        P_before := P_before, X_before := X_before, hs_before := hs_before }
    have hcL_len : cL.len = c.len - s := by dsimp only [cL, s, GroupCell.len]; ring
    have hcR_len : cR.len = s := rfl
    have hratioL : |cL.bal| / cL.len ≤ ratioBound n (stepCount + 1) := by
      simpa [cL, hcL_len] using heval.2.2.2.2
    have hratioR : |cR.bal| / cR.len ≤ ratioBound n (stepCount + 1) := heval.2.2.1
    have hwf' := hwf.of_split ha hidx (pt := x) (cL := cL) (cR := cR) (τ := τ)
      rfl rfl rfl rfl hxL hxR rfl rfl rfl (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)
      hratioL hratioR
    have hgrid' : cellGrid (splitListAt grp.cells idx cL cR) = insert x grp.grid :=
      cellGrid_splitListAt hwf.cells_wf hidx rfl rfl
    have hnewLen_le : s ≤ (1 + η n) * s := by nlinarith
    refine ⟨?_, rfl⟩
    exact
      { groupIdx_eq := rfl
        members_eq := ⟨rfl, rfl, rfl, rfl, rfl⟩
        wf' := hwf'
        pt_mem_grid := by
          change x ∈ cellGrid (splitListAt grp.cells idx cL cR)
          rw [hgrid']; exact Finset.mem_insert_self _ _
        grid_subset := by
          change cellGrid (splitListAt grp.cells idx cL cR) ⊆ insert x grp.grid
          rw [hgrid']
        prefix_conserve := fun σ' hσ' y hy =>
          groupValuation_split_val_Icc_zero_eq hwf.cells_wf hidx (cL := cL) (cR := cR) (pt := x)
            rfl rfl rfl rfl hxL hxR (by dsimp only [cL, cR]; ring)
            ha0 ha_lt ha'0 ha'_lt hσ' hwf.bal_ratio_le hwf'.bal_ratio_le hy
        tau_spec := Or.inr ⟨τ, rfl, rfl, rfl,
          fun nm hnm =>
            (splitListAt_mem_names_iff hidx (cL := cL) (cR := cR) (fresh := nextName)
              (Or.inr ⟨rfl, rfl⟩) nm).mp hnm,
          rfl, rfl, rfl, rfl, hX_eq, rfl, hs_pos,
          congrArg (chooseTransfer n grp.groupIdx s) hF_eq,
          hs_pos, hnewLen_le,
          cell_len_le_two_mul_chooseTransfer_div_α (n := n) hn hgk hs_pos hF_lt hnewLen_le⟩ }

lemma groupEvalStep_spec {n : ℕ} (hn : 10 ≤ n) {stepCount nextName : ℕ}
    (hlt : stepCount < Q n)
    {blockGrid : ℕ → Finset ℝ} {buyerPoints : Fin n → Finset ℝ}
    {P_before : Finset ℝ} {hs_before : List ℝ}
    (hX_card : (gridShortfalls n P_before).card ≤ 2 ^ (Q n + 1))
    (hhs_len : hs_before.length ≤ Q n)
    {grp : GroupState n} (hgk : grp.groupIdx ≤ k n)
    (hwf : grp.WF stepCount nextName blockGrid buyerPoints)
    {a : Fin n} (ha : a ∈ grp.members) {x : ℝ} (hxCake : x ∈ Cake) :
    let res := groupEvalStep grp.groupIdx (stepCount + 1) nextName P_before hs_before
      grp (grp.memberSign a) x
    GroupStepOutcome stepCount nextName blockGrid buyerPoints P_before hs_before
      grp a res.1 res.2.1 res.2.2.1 x ∧
    res.2.2.2 = (groupValuation res.1.cells (grp.memberSign a)).val (Set.Icc 0 x) ∧
    (x ∈ grp.grid → res.2.2.1 = none ∧ res.1.cells = grp.cells) := by
  dsimp only
  unfold groupEvalStep
  split_ifs with hxGrid hex
  · refine ⟨?_, rfl, fun _ => ⟨rfl, rfl⟩⟩
    exact
      { groupIdx_eq := rfl
        members_eq := ⟨rfl, rfl, rfl, rfl, rfl⟩
        wf' := hwf.mono_step le_rfl rfl (by
          intro m hm
          by_cases hma : m = a
          · subst hma
            rw [Function.update_self]
            exact Finset.insert_subset hxGrid (hwf.member_points_subset_grid m hm)
          · rw [Function.update_of_ne hma]
            exact hwf.member_points_subset_grid m hm)
        pt_mem_grid := hxGrid
        grid_subset := Finset.subset_insert _ _
        prefix_conserve := fun _ _ _ _ => rfl
        tau_spec := Or.inl ⟨rfl, rfl, rfl, rfl⟩ }
  · have hF_lt : (distanceSet (gridShortfalls n P_before) hs_before).card < M n :=
      distanceSet_card_lt_M hX_card hhs_len
    obtain ⟨ho, hr⟩ := groupEvalSplitAt_spec hn hlt rfl rfl hF_lt hgk hwf ha
      (Nat.find hex) (Nat.find_spec hex).choose
      (Nat.find_spec hex).choose_spec.1 (Nat.find_spec hex).choose_spec.2
    exact ⟨ho, hr, fun hmem => absurd hmem hxGrid⟩
  · exact absurd (hwf.cells_wf.exists_unique_open_cell hxCake hxGrid) hex

private lemma groupInvSplitAt_spec {n : ℕ} (hn : 10 ≤ n) {stepCount nextName : ℕ}
    (hlt : stepCount < Q n)
    {blockGrid : ℕ → Finset ℝ} {buyerPoints : Fin n → Finset ℝ}
    {P_before X_before F : Finset ℝ} {hs_before : List ℝ}
    (hX_eq : X_before = gridShortfalls n P_before)
    (hF_eq : F = distanceSet X_before hs_before)
    (hF_lt : F.card < M n)
    {grp : GroupState n} (hgk : grp.groupIdx ≤ k n)
    (hwf : grp.WF stepCount nextName blockGrid buyerPoints)
    {a : Fin n} (ha : a ∈ grp.members)
    (idx : ℕ) (hidx : idx < grp.cells.length)
    {target : ℝ}
    (htL : cumSignedVal grp.cells (grp.memberSign a) idx < target)
    (htR : target < cumSignedVal grp.cells (grp.memberSign a) (idx + 1)) :
    let res := groupInvSplitAt grp.groupIdx (stepCount + 1) nextName P_before X_before F hs_before
      grp idx hidx (grp.memberSign a) target
    GroupStepOutcome stepCount nextName blockGrid buyerPoints P_before hs_before
      grp a res.1 res.2.1 res.2.2.1 res.2.2.2 ∧
    res.2.2.2 ∈ Cake ∧
    (groupValuation res.1.cells (grp.memberSign a)).val (Set.Icc 0 res.2.2.2) = target := by
  let σ := grp.memberSign a
  have hσ : |σ| ≤ 1 := grp.abs_memberSign_le_one a
  have ha0 : 0 ≤ ratioBound n stepCount := ratioBound_nonneg n stepCount
  have ha_lt : ratioBound n stepCount < 1 / 4 :=
    ratioBound_lt_one_div_four n (le_of_lt hlt)
  have ha'0 : 0 ≤ ratioBound n (stepCount + 1) := ratioBound_nonneg n (stepCount + 1)
  have ha'_lt : ratioBound n (stepCount + 1) < 1 / 4 :=
    ratioBound_lt_one_div_four n hlt
  have hη0 : 0 < η n := η_pos n
  have hη64 : η n ≤ 1 / 64 := η_le_one_div_64 hn
  let c := grp.cells[idx]'hidx
  have hd_pos : 0 < c.len := hwf.cells_wf.getElem_len_pos idx hidx
  have hc_ratio : |c.bal| / c.len ≤ ratioBound n stepCount :=
    hwf.bal_ratio_le c (List.getElem_mem hidx)
  have hcum_succ :
      cumSignedVal grp.cells σ (idx + 1) = cumSignedVal grp.cells σ idx + c.signedVal σ := by
    unfold cumSignedVal
    have htake :
        (grp.cells.take (idx + 1)).map (fun cell => cell.signedVal σ) =
          (grp.cells.take idx).map (fun cell => cell.signedVal σ) ++ [c.signedVal σ] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hidx, List.map_append]
      rfl
    rw [htake, List.sum_append]
    simp
  have hc_val_le : c.signedVal σ ≤ (1 + ratioBound n stepCount) * c.len := by
    have habs_bal : |c.bal| ≤ ratioBound n stepCount * c.len :=
      (div_le_iff₀ hd_pos).mp hc_ratio
    have habs_σbal : |σ * c.bal| ≤ ratioBound n stepCount * c.len := by
      rw [abs_mul]
      calc |σ| * |c.bal|
          ≤ 1 * (ratioBound n stepCount * c.len) :=
            mul_le_mul hσ habs_bal (abs_nonneg _) zero_le_one
        _ = ratioBound n stepCount * c.len := one_mul _
    have hle_σbal : σ * c.bal ≤ ratioBound n stepCount * c.len := (abs_le.mp habs_σbal).2
    unfold GroupCell.signedVal
    linarith
  have hsL_pos : 0 < target - cumSignedVal grp.cells σ idx := sub_pos.mpr htL
  have hsR_pos : 0 < cumSignedVal grp.cells σ (idx + 1) - target := sub_pos.mpr htR
  have hs_sum :
      (target - cumSignedVal grp.cells σ idx) +
      (cumSignedVal grp.cells σ (idx + 1) - target) = c.signedVal σ := by
    linarith
  dsimp only
  unfold groupInvSplitAt
  dsimp only
  split_ifs with hle
  · let s := target - cumSignedVal grp.cells σ idx
    have hs_pos : 0 < s := hsL_pos
    have hs_bound : s ≤ (1 + ratioBound n stepCount) * c.len / 2 := by
      have hle' : target - cumSignedVal grp.cells σ idx ≤
          cumSignedVal grp.cells σ (idx + 1) - target := hle
      dsimp only [s]
      linarith
    let h := chooseTransfer n grp.groupIdx s F
    have hh0 := chooseTransfer_pos hn grp.groupIdx hs_pos F
    have hh_lt := chooseTransfer_lt_η_mul hn grp.groupIdx hs_pos hF_lt
    have hinv := inv_split_step hd_pos ha0 ha_lt hη0 hη64 hc_ratio
      hs_pos hs_bound hσ hh0 hh_lt
    let newLen := s - σ * h
    let pt := c.left + newLen
    have hnewLen_pos : 0 < newLen := hinv.2.2.1
    have hnewLen_lt : newLen < 3 * c.len / 4 := hinv.2.2.2.1
    have hptL : c.left < pt := by simp [pt]; linarith
    have hptR : pt < c.right := by
      have : c.left + newLen < c.left + c.len := by linarith
      simpa [pt, GroupCell.len] using this
    let cL : GroupCell := { left := c.left, right := pt, name := nextName, bal := h }
    let cR : GroupCell := { left := pt, right := c.right, name := c.name, bal := c.bal - h }
    let τ : TransferRecord :=
      { time := stepCount + 1, group := grp.groupIdx, donor := c.name, recip := nextName,
        sParam := s, amount := h, newLen := newLen,
        P_before := P_before, X_before := X_before, hs_before := hs_before }
    have hcL_len : cL.len = newLen := by simp [cL, pt, GroupCell.len]
    have hcR_len : cR.len = c.len - newLen := by dsimp only [cR, pt, GroupCell.len]; ring
    have hratioL : |cL.bal| / cL.len ≤ ratioBound n (stepCount + 1) := by
      simpa [cL, hcL_len] using hinv.2.2.2.2.2.2.2.1
    have hratioR : |cR.bal| / cR.len ≤ ratioBound n (stepCount + 1) := by
      simpa [cR, hcR_len] using hinv.2.2.2.2.2.2.2.2.2
    have hwf' := hwf.of_split ha hidx (pt := pt) (cL := cL) (cR := cR) (τ := τ)
      rfl rfl rfl rfl hptL hptR rfl rfl rfl (Or.inl ⟨rfl, rfl, hcL_len, rfl, rfl⟩)
      hratioL hratioR
    have hgrid' : cellGrid (splitListAt grp.cells idx cL cR) = insert pt grp.grid :=
      cellGrid_splitListAt hwf.cells_wf hidx rfl rfl
    have hpt_grid' : pt ∈ cellGrid (splitListAt grp.cells idx cL cR) := by
      rw [hgrid']; exact Finset.mem_insert_self _ _
    have hpt_cake : pt ∈ Cake := hwf'.cells_wf.isGrid.subset_cake pt hpt_grid'
    have hval :
        (groupValuation (splitListAt grp.cells idx cL cR) σ).val (Set.Icc 0 pt) = target := by
      rw [groupValuation_split_val_Icc_zero_pt hwf.cells_wf hidx (cL := cL) (cR := cR) (pt := pt)
            rfl rfl rfl rfl hptL hptR ha'0 ha'_lt hσ hwf'.bal_ratio_le]
      have hcL_val : cL.signedVal σ = s := by
        simp only [GroupCell.signedVal, hcL_len, cL, newLen]; ring
      rw [hcL_val]
      change cumSignedVal grp.cells σ idx + s = target
      dsimp only [s]
      ring
    refine ⟨?_, hpt_cake, hval⟩
    exact
      { groupIdx_eq := rfl
        members_eq := ⟨rfl, rfl, rfl, rfl, rfl⟩
        wf' := hwf'
        pt_mem_grid := hpt_grid'
        grid_subset := by
          change cellGrid (splitListAt grp.cells idx cL cR) ⊆ insert pt grp.grid
          rw [hgrid']
        prefix_conserve := fun σ' hσ' y hy =>
          groupValuation_split_val_Icc_zero_eq hwf.cells_wf hidx (cL := cL) (cR := cR) (pt := pt)
            rfl rfl rfl rfl hptL hptR (by dsimp only [cL, cR]; ring)
            ha0 ha_lt ha'0 ha'_lt hσ' hwf.bal_ratio_le hwf'.bal_ratio_le hy
        tau_spec := Or.inr ⟨τ, rfl, rfl, rfl,
          fun nm hnm =>
            (splitListAt_mem_names_iff hidx (cL := cL) (cR := cR) (fresh := nextName)
              (Or.inl ⟨rfl, rfl⟩) nm).mp hnm,
          rfl, rfl, rfl, rfl, hX_eq, rfl, hs_pos,
          congrArg (chooseTransfer n grp.groupIdx s) hF_eq,
          hnewLen_pos, hinv.2.1,
          cell_len_le_two_mul_chooseTransfer_div_α (n := n) hn hgk hs_pos hF_lt hinv.2.1⟩ }
  · let s := cumSignedVal grp.cells σ (idx + 1) - target
    have hs_pos : 0 < s := hsR_pos
    have hs_bound : s ≤ (1 + ratioBound n stepCount) * c.len / 2 := by
      have hgt' : cumSignedVal grp.cells σ (idx + 1) - target <
          target - cumSignedVal grp.cells σ idx := lt_of_not_ge hle
      dsimp only [s]
      linarith
    let h := chooseTransfer n grp.groupIdx s F
    have hh0 := chooseTransfer_pos hn grp.groupIdx hs_pos F
    have hh_lt := chooseTransfer_lt_η_mul hn grp.groupIdx hs_pos hF_lt
    have hinv := inv_split_step hd_pos ha0 ha_lt hη0 hη64 hc_ratio
      hs_pos hs_bound hσ hh0 hh_lt
    let newLen := s - σ * h
    let pt := c.right - newLen
    have hnewLen_pos : 0 < newLen := hinv.2.2.1
    have hnewLen_lt : newLen < 3 * c.len / 4 := hinv.2.2.2.1
    have hptL : c.left < pt := by
      have : c.right - c.len < c.right - newLen := by linarith
      simpa [pt, GroupCell.len] using this
    have hptR : pt < c.right := by simp [pt]; linarith
    let cL : GroupCell := { left := c.left, right := pt, name := c.name, bal := c.bal - h }
    let cR : GroupCell := { left := pt, right := c.right, name := nextName, bal := h }
    let τ : TransferRecord :=
      { time := stepCount + 1, group := grp.groupIdx, donor := c.name, recip := nextName,
        sParam := s, amount := h, newLen := newLen,
        P_before := P_before, X_before := X_before, hs_before := hs_before }
    have hcL_len : cL.len = c.len - newLen := by dsimp only [cL, pt, GroupCell.len]; ring
    have hcR_len : cR.len = newLen := by simp [cR, pt, GroupCell.len]
    have hratioL : |cL.bal| / cL.len ≤ ratioBound n (stepCount + 1) := by
      simpa [cL, hcL_len] using hinv.2.2.2.2.2.2.2.2.2
    have hratioR : |cR.bal| / cR.len ≤ ratioBound n (stepCount + 1) := by
      simpa [cR, hcR_len] using hinv.2.2.2.2.2.2.2.1
    have hwf' := hwf.of_split ha hidx (pt := pt) (cL := cL) (cR := cR) (τ := τ)
      rfl rfl rfl rfl hptL hptR rfl rfl rfl (Or.inr ⟨rfl, rfl, rfl, rfl, hcR_len⟩)
      hratioL hratioR
    have hgrid' : cellGrid (splitListAt grp.cells idx cL cR) = insert pt grp.grid :=
      cellGrid_splitListAt hwf.cells_wf hidx rfl rfl
    have hpt_grid' : pt ∈ cellGrid (splitListAt grp.cells idx cL cR) := by
      rw [hgrid']; exact Finset.mem_insert_self _ _
    have hpt_cake : pt ∈ Cake := hwf'.cells_wf.isGrid.subset_cake pt hpt_grid'
    have hval :
        (groupValuation (splitListAt grp.cells idx cL cR) σ).val (Set.Icc 0 pt) = target := by
      rw [groupValuation_split_val_Icc_zero_pt hwf.cells_wf hidx (cL := cL) (cR := cR) (pt := pt)
            rfl rfl rfl rfl hptL hptR ha'0 ha'_lt hσ hwf'.bal_ratio_le]
      have hcL_val : cL.signedVal σ = c.signedVal σ - s := by
        simp only [GroupCell.signedVal, hcL_len, cL, newLen]; ring
      rw [hcL_val]
      change cumSignedVal grp.cells σ idx + (c.signedVal σ - s) = target
      dsimp only [s]
      linarith
    refine ⟨?_, hpt_cake, hval⟩
    exact
      { groupIdx_eq := rfl
        members_eq := ⟨rfl, rfl, rfl, rfl, rfl⟩
        wf' := hwf'
        pt_mem_grid := hpt_grid'
        grid_subset := by
          change cellGrid (splitListAt grp.cells idx cL cR) ⊆ insert pt grp.grid
          rw [hgrid']
        prefix_conserve := fun σ' hσ' y hy =>
          groupValuation_split_val_Icc_zero_eq hwf.cells_wf hidx (cL := cL) (cR := cR) (pt := pt)
            rfl rfl rfl rfl hptL hptR (by dsimp only [cL, cR]; ring)
            ha0 ha_lt ha'0 ha'_lt hσ' hwf.bal_ratio_le hwf'.bal_ratio_le hy
        tau_spec := Or.inr ⟨τ, rfl, rfl, rfl,
          fun nm hnm =>
            (splitListAt_mem_names_iff hidx (cL := cL) (cR := cR) (fresh := nextName)
              (Or.inr ⟨rfl, rfl⟩) nm).mp hnm,
          rfl, rfl, rfl, rfl, hX_eq, rfl, hs_pos,
          congrArg (chooseTransfer n grp.groupIdx s) hF_eq,
          hnewLen_pos, hinv.2.1,
          cell_len_le_two_mul_chooseTransfer_div_α (n := n) hn hgk hs_pos hF_lt hinv.2.1⟩ }

lemma groupInvStep_spec {n : ℕ} (hn : 10 ≤ n) {stepCount nextName : ℕ}
    (hlt : stepCount < Q n)
    {blockGrid : ℕ → Finset ℝ} {buyerPoints : Fin n → Finset ℝ}
    {P_before : Finset ℝ} {hs_before : List ℝ}
    (hX_card : (gridShortfalls n P_before).card ≤ 2 ^ (Q n + 1))
    (hhs_len : hs_before.length ≤ Q n)
    {grp : GroupState n} (hgk : grp.groupIdx ≤ k n)
    (hwf : grp.WF stepCount nextName blockGrid buyerPoints)
    {a : Fin n} (ha : a ∈ grp.members) {target : ℝ} (htCake : target ∈ Cake) :
    let res := groupInvStep grp.groupIdx (stepCount + 1) nextName P_before hs_before
      grp (grp.memberSign a) target
    GroupStepOutcome stepCount nextName blockGrid buyerPoints P_before hs_before
      grp a res.1 res.2.1 res.2.2.1 res.2.2.2 ∧
    res.2.2.2 ∈ Cake ∧
    (groupValuation res.1.cells (grp.memberSign a)).val (Set.Icc 0 res.2.2.2) = target := by
  let σ := grp.memberSign a
  have hσ : |σ| ≤ 1 := grp.abs_memberSign_le_one a
  have ha0 : 0 ≤ ratioBound n stepCount := ratioBound_nonneg n stepCount
  have ha_lt : ratioBound n stepCount < 1 / 4 :=
    ratioBound_lt_one_div_four n (le_of_lt hlt)
  dsimp only
  unfold groupInvStep
  split_ifs with hgrid hex
  · let k := Nat.find hgrid
    have hk : k ≤ grp.cells.length := (Nat.find_spec hgrid).1
    have hk_val : cumSignedVal grp.cells σ k = target := (Nat.find_spec hgrid).2
    let pt := (cellPtsList grp.cells)[k]'(by simp; omega)
    have hpt_grid : pt ∈ grp.grid := by
      rw [GroupState.grid, cellGrid, List.mem_toFinset]
      exact List.getElem_mem _
    have hpt_cake : pt ∈ Cake := hwf.cells_wf.isGrid.subset_cake pt hpt_grid
    have hval : (groupValuation grp.cells σ).val (Set.Icc 0 pt) = target := by
      rw [groupValuation_val_Icc_zero_pts hwf.cells_wf ha0 ha_lt hσ hwf.bal_ratio_le k hk]
      exact hk_val
    refine ⟨?_, hpt_cake, hval⟩
    exact
      { groupIdx_eq := rfl
        members_eq := ⟨rfl, rfl, rfl, rfl, rfl⟩
        wf' := hwf.mono_step le_rfl rfl (by
          intro m hm
          by_cases hma : m = a
          · subst hma
            rw [Function.update_self]
            exact Finset.insert_subset hpt_grid (hwf.member_points_subset_grid m hm)
          · rw [Function.update_of_ne hma]
            exact hwf.member_points_subset_grid m hm)
        pt_mem_grid := hpt_grid
        grid_subset := Finset.subset_insert _ _
        prefix_conserve := fun _ _ _ _ => rfl
        tau_spec := Or.inl ⟨rfl, rfl, rfl, rfl⟩ }
  · have hF_lt : (distanceSet (gridShortfalls n P_before) hs_before).card < M n :=
      distanceSet_card_lt_M hX_card hhs_len
    exact groupInvSplitAt_spec hn hlt rfl rfl hF_lt hgk hwf ha
      (Nat.find hex) (Nat.find_spec hex).1
      (Nat.find_spec hex).2.1 (Nat.find_spec hex).2.2
  · exfalso
    have hcum0 : cumSignedVal grp.cells σ 0 = 0 := by simp [cumSignedVal]
    have hcumM : cumSignedVal grp.cells σ grp.cells.length = 1 := by
      have hpts := groupValuation_val_Icc_zero_pts hwf.cells_wf ha0 ha_lt hσ
        hwf.bal_ratio_le grp.cells.length le_rfl
      rw [hwf.cells_wf.cellPtsList_last] at hpts
      have hcake := groupValuation_val_cake hwf.cells_wf ha0 ha_lt hσ
        hwf.bal_ratio_le hwf.bal_sum_zero
      change (groupValuation grp.cells σ).val (Set.Icc 0 1) = 1 at hcake
      unfold cumSignedVal
      rw [← hpts, hcake]
    exact hex (exists_interval_of_endpoints (cumSignedVal grp.cells σ) grp.cells.length
      (hcum0 ▸ htCake.1) (hcumM ▸ htCake.2) (fun k hk hkeq => hgrid ⟨k, hk, hkeq⟩))

/-! #### Full Adversary Step (`advQueryStep`, `maybeSelectGroup`, `advStep`) -/

/-- Append an optional `TransferRecord` to the global transfer history. -/
def appendOptTransfer (trs : List TransferRecord) : Option TransferRecord → List TransferRecord
  | none => trs
  | some τ => trs ++ [τ]

/-- Phase A of `advStep`: answer prefix query `q`, update the queried group (if selected),
record any new transfer, and record the query coordinate `pt` in `allGrid`, `buyerPoints`,
and `blockCounts`. Returns `(stMid, reply, queryPoint)`. -/
def advQueryStep {n : ℕ} (st : AdvState n) (q : PrefixQuery n) : AdvState n × ℝ × ℝ :=
  let a := q.buyer
  let time := st.stepCount + 1
  let hs_before := st.transfers.map TransferRecord.amount
  match findGroupIdx? st.groups a with
  | none =>
      let r : ℝ := match q with | .eval _ x => x | .inv _ target => target
      let pt : ℝ := r
      let stMid : AdvState n :=
        { st with
          stepCount := time
          allGrid := insert pt st.allGrid
          buyerPoints := Function.update st.buyerPoints a (insert pt (st.buyerPoints a))
          blockCounts := Function.update st.blockCounts a (st.blockCounts a + 1) }
      (stMid, r, pt)
  | some idx =>
      if hidx : idx < st.groups.length then
        let grp := st.groups[idx]'hidx
        let σ := grp.memberSign a
        match q with
        | .eval _ x =>
            let (grp', nextName', optTau, r) :=
              groupEvalStep grp.groupIdx time st.nextName st.allGrid hs_before grp σ x
            let stMid : AdvState n :=
              { st with
                stepCount := time
                allGrid := insert x st.allGrid
                buyerPoints := Function.update st.buyerPoints a (insert x (st.buyerPoints a))
                blockCounts := Function.update st.blockCounts a (st.blockCounts a + 1)
                groups := st.groups.set idx grp'
                nextName := nextName'
                transfers := appendOptTransfer st.transfers optTau }
            (stMid, r, x)
        | .inv _ target =>
            let (grp', nextName', optTau, pt) :=
              groupInvStep grp.groupIdx time st.nextName st.allGrid hs_before grp σ target
            let stMid : AdvState n :=
              { st with
                stepCount := time
                allGrid := insert pt st.allGrid
                buyerPoints := Function.update st.buyerPoints a (insert pt (st.buyerPoints a))
                blockCounts := Function.update st.blockCounts a (st.blockCounts a + 1)
                groups := st.groups.set idx grp'
                nextName := nextName'
                transfers := appendOptTransfer st.transfers optTau }
            (stMid, pt, pt)
      else
        let r : ℝ := match q with | .eval _ x => x | .inv _ target => target
        ({ st with stepCount := time }, r, r)

/-- Select the 5 least-queried unselected buyers at the end of a completed block. -/
def selectGroupNow {n : ℕ} (stMid : AdvState n)
    (h5 : 5 ≤ (selectFiveList stMid.blockCounts stMid.unselected).length) : AdvState n :=
  let L := selectFiveList stMid.blockCounts stMid.unselected
  let g_new := stMid.groups.length + 1
  let p1 := L[0]'(Nat.lt_of_lt_of_le (by decide) h5)
  let p2 := L[1]'(Nat.lt_of_lt_of_le (by decide) h5)
  let m1 := L[2]'(Nat.lt_of_lt_of_le (by decide) h5)
  let m2 := L[3]'(Nat.lt_of_lt_of_le (by decide) h5)
  let obs := L[4]'(Nat.lt_of_lt_of_le (by decide) h5)
  let sel := selectFive stMid.blockCounts stMid.unselected
  let initG := stMid.blockGrid (g_new - 1) ∪ sel.biUnion stMid.buyerPoints
  let icells := initCellsOfGrid initG stMid.nextName
  let newGrp : GroupState n :=
    { groupIdx := g_new
      p1 := p1, p2 := p2, m1 := m1, m2 := m2, obs := obs
      initGrid := initG
      initCells := icells
      cells := icells
      transfers := [] }
  { stMid with
    blockGrid := Function.update stMid.blockGrid g_new stMid.allGrid
    blockCounts := fun _ => 0
    unselected := stMid.unselected \ sel
    groups := stMid.groups ++ [newGrp]
    nextName := stMid.nextName + numCells initG }

/-- Phase B of `advStep`: if `stMid.stepCount` completes a block of `(k n)^2` queries,
record `blockGrid g = allGrid`, deterministically select the 5 least-queried unselected buyers
using `selectFiveList`, initialize their shared group grid `G_g`, and reset `blockCounts` to `0`. -/
def maybeSelectGroup {n : ℕ} (stMid : AdvState n) : AdvState n :=
  if stMid.stepCount % (k n) ^ 2 = 0 then
    if h5 : 5 ≤ (selectFiveList stMid.blockCounts stMid.unselected).length then
      selectGroupNow stMid h5
    else
      stMid
  else
    stMid

/-- Full single-query adversary transition `(st', reply) = advStep st q`
(Section 2.2, pp. 2–4, lines 106–144). -/
def advStep {n : ℕ} (st : AdvState n) (q : PrefixQuery n) : AdvState n × ℝ :=
  let (stMid, r, _pt) := advQueryStep st q
  (maybeSelectGroup stMid, r)

/-! #### Invariance of `realizeProfile` Across End-of-Block Group Selection -/

private lemma lt_length_of_findGroupIdx?_eq_some {n : ℕ} :
    ∀ (groups : List (GroupState n)) (a : Fin n) (idx : ℕ),
      findGroupIdx? groups a = some idx → idx < groups.length
  | [], _, _, h => by simp [findGroupIdx?] at h
  | grp :: rest, a, idx, h => by
      simp only [findGroupIdx?] at h
      split_ifs at h with hm
      · injection h with h0; subst h0; exact Nat.zero_lt_succ _
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨j, hj, rfl⟩ := h
        exact Nat.succ_lt_succ (lt_length_of_findGroupIdx?_eq_some rest a j hj)

/-- Selecting a new group at the end of a block initializes all its cell balances to `0`,
leaving `realizeProfile` identically equal for every buyer `i : Fin n`! -/
lemma realizeProfile_maybeSelectGroup {n : ℕ} (stMid : AdvState n)
    (hbg : ∀ g : ℕ, IsGrid (stMid.blockGrid g))
    (hpts : ∀ j : Fin n, ∀ x ∈ stMid.buyerPoints j, x ∈ Cake) :
    realizeProfile (maybeSelectGroup stMid) = realizeProfile stMid := by
  funext i
  unfold maybeSelectGroup
  split_ifs with hmod h5
  · unfold selectGroupNow
    dsimp only
    let g_new := stMid.groups.length + 1
    let L := selectFiveList stMid.blockCounts stMid.unselected
    let sel := selectFive stMid.blockCounts stMid.unselected
    let initG := stMid.blockGrid (g_new - 1) ∪ sel.biUnion stMid.buyerPoints
    let icells := initCellsOfGrid initG stMid.nextName
    let newGrp : GroupState n :=
      { groupIdx := g_new
        p1 := L[0]'(Nat.lt_of_lt_of_le (by decide) h5)
        p2 := L[1]'(Nat.lt_of_lt_of_le (by decide) h5)
        m1 := L[2]'(Nat.lt_of_lt_of_le (by decide) h5)
        m2 := L[3]'(Nat.lt_of_lt_of_le (by decide) h5)
        obs := L[4]'(Nat.lt_of_lt_of_le (by decide) h5)
        initGrid := initG, initCells := icells, cells := icells, transfers := [] }
    have hinitG : IsGrid initG := by
      refine (hbg (g_new - 1)).union ?_
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨j, _, hxj⟩ := hx
      exact hpts j x hxj
    cases hfind : findGroupIdx? stMid.groups i with
    | some idx =>
        have hidx : idx < stMid.groups.length :=
          lt_length_of_findGroupIdx?_eq_some stMid.groups i idx hfind
        have hfind' : findGroupIdx? (stMid.groups ++ [newGrp]) i = some idx :=
          findGroupIdx?_append_of_some stMid.groups newGrp i idx hfind
        have hidx' : idx < (stMid.groups ++ [newGrp]).length := by simp; omega
        rw [realizeProfile_of_findGroupIdx?_some (st := { stMid with
              blockGrid := Function.update stMid.blockGrid g_new stMid.allGrid
              blockCounts := fun _ => 0
              unselected := stMid.unselected \ sel
              groups := stMid.groups ++ [newGrp]
              nextName := stMid.nextName + numCells initG }) hfind' hidx',
            realizeProfile_of_findGroupIdx?_some hfind hidx]
        simp [List.getElem_append_left hidx]
    | none =>
        rw [realizeProfile_of_findGroupIdx?_none hfind]
        have hfind' := findGroupIdx?_append_of_none stMid.groups newGrp i hfind
        by_cases hmem : i ∈ newGrp.members
        · simp only [hmem, ↓reduceIte] at hfind'
          have hlen_lt : stMid.groups.length < (stMid.groups ++ [newGrp]).length := by simp
          rw [realizeProfile_of_findGroupIdx?_some (st := { stMid with
                blockGrid := Function.update stMid.blockGrid g_new stMid.allGrid
                blockCounts := fun _ => 0
                unselected := stMid.unselected \ sel
                groups := stMid.groups ++ [newGrp]
                nextName := stMid.nextName + numCells initG }) hfind' hlen_lt]
          have hget : (stMid.groups ++ [newGrp])[stMid.groups.length]'hlen_lt = newGrp := by
            simp
          rw [hget]
          exact groupValuation_of_bal_zero (cellsWF_initCellsOfGrid hinitG stMid.nextName)
            (fun _ hc => initCellsOfGrid_bal_zero hc) (newGrp.memberSign i)
        · simp only [hmem, ↓reduceIte] at hfind'
          rw [realizeProfile_of_findGroupIdx?_none (st := { stMid with
                blockGrid := Function.update stMid.blockGrid g_new stMid.allGrid
                blockCounts := fun _ => 0
                unselected := stMid.unselected \ sel
                groups := stMid.groups ++ [newGrp]
                nextName := stMid.nextName + numCells initG }) hfind']
  · rfl
  · rfl

/-! #### Invariant Preservation (`MidWF`, `advQueryStep_midWF`, `maybeSelectGroup_wf`, `advStep_wf`) -/

/-- Intermediate well-formedness between `advQueryStep` (Phase A) and `maybeSelectGroup` (Phase B). -/
structure MidWF {n : ℕ} (st : AdvState n) : Prop where
  hn : 10 ≤ n
  stepCount_pos : 1 ≤ st.stepCount
  stepCount_le_Q : st.stepCount ≤ Q n
  allGrid_isGrid : IsGrid st.allGrid
  allGrid_card_le : st.allGrid.card ≤ st.stepCount + 2
  blockGrid_zero : st.blockGrid 0 = {(0 : ℝ), 1}
  blockGrid_isGrid : ∀ g : ℕ, IsGrid (st.blockGrid g)
  blockGrid_mono : ∀ g : ℕ, 1 ≤ g → g ≤ st.groups.length →
    st.blockGrid (g - 1) ⊆ st.blockGrid g
  blockGrid_subset_allGrid : ∀ g : ℕ, g ≤ st.groups.length →
    st.blockGrid g ⊆ st.allGrid
  buyerPoints_subset_allGrid : ∀ i : Fin n, st.buyerPoints i ⊆ st.allGrid
  groups_length_prev : st.groups.length = (st.stepCount - 1) / (k n) ^ 2
  sum_blockCounts_prev : (∑ i : Fin n, st.blockCounts i) = (st.stepCount - 1) % (k n) ^ 2 + 1
  sdiff_buyerPoints_card_le : ∀ i : Fin n,
    (st.buyerPoints i \ st.blockGrid st.groups.length).card ≤ st.blockCounts i
  groups_idx : ∀ (i : ℕ) (hi : i < st.groups.length), (st.groups[i]'hi).groupIdx = i + 1
  groups_wf : ∀ grp ∈ st.groups,
    grp.WF st.stepCount st.nextName st.blockGrid st.buyerPoints
  groups_grid_subset_allGrid : ∀ grp ∈ st.groups, grp.grid ⊆ st.allGrid
  groups_disjoint : ∀ (i j : ℕ) (hi : i < st.groups.length) (hj : j < st.groups.length),
    i ≠ j → Disjoint (st.groups[i]'hi).members (st.groups[j]'hj).members
  groups_names_disjoint : ∀ (i j : ℕ) (hi : i < st.groups.length) (hj : j < st.groups.length),
    i ≠ j →
    Disjoint ((st.groups[i]'hi).cells.map GroupCell.name).toFinset
             ((st.groups[j]'hj).cells.map GroupCell.name).toFinset
  unselected_disjoint : ∀ grp ∈ st.groups, Disjoint st.unselected grp.members
  buyers_cover : ∀ a : Fin n, a ∈ st.unselected ∨ ∃ grp ∈ st.groups, a ∈ grp.members
  group_transfers_eq_filter : ∀ grp ∈ st.groups,
    grp.transfers = st.transfers.filter (fun τ => τ.group = grp.groupIdx)
  transfers_length_le : st.transfers.length ≤ st.stepCount
  transfers_time_sorted : (st.transfers.map TransferRecord.time).SortedLT
  transfers_recip_nodup : (st.transfers.map TransferRecord.recip).Nodup
  transfers_spec : ∀ (idx : ℕ) (hidx : idx < st.transfers.length),
    let τ := st.transfers[idx]'hidx
    1 ≤ τ.time ∧ τ.time ≤ st.stepCount ∧
    1 ≤ τ.group ∧ τ.group ≤ st.groups.length ∧
    τ.group * (k n) ^ 2 < τ.time ∧
    τ.recip < st.nextName ∧
    IsGrid τ.P_before ∧
    τ.P_before ⊆ st.allGrid ∧
    τ.P_before.card ≤ τ.time + 1 ∧
    (∀ i : ℕ, i * (k n) ^ 2 < τ.time → st.blockGrid i ⊆ τ.P_before) ∧
    τ.X_before = gridShortfalls n τ.P_before ∧
    τ.hs_before = (st.transfers.take idx).map TransferRecord.amount ∧
    0 < τ.sParam ∧
    τ.amount = chooseTransfer n τ.group τ.sParam (distanceSet τ.X_before τ.hs_before) ∧
    0 < τ.newLen ∧
    τ.newLen ≤ (1 + η n) * τ.sParam ∧
    τ.newLen ≤ 2 * τ.amount / α n τ.group

private lemma sdiff_insert_card_le {α : Type*} [DecidableEq α] (S B : Finset α) (x : α) :
    (insert x S \ B).card ≤ (S \ B).card + 1 := by
  have hsub : insert x S \ B ⊆ insert x (S \ B) := by
    intro y hy
    rw [Finset.mem_sdiff, Finset.mem_insert] at hy
    rw [Finset.mem_insert, Finset.mem_sdiff]
    rcases hy with ⟨rfl | hyS, hyB⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hyS, hyB⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le x (S \ B))

private lemma sum_update_succ {n : ℕ} (cnt : Fin n → ℕ) (a : Fin n) :
    (∑ i : Fin n, Function.update cnt a (cnt a + 1) i) = (∑ i : Fin n, cnt i) + 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase Finset.univ cnt (Finset.mem_univ a),
      Function.update_self]
  have heq :
      (∑ i ∈ Finset.univ.erase a, Function.update cnt a (cnt a + 1) i) =
      ∑ i ∈ Finset.univ.erase a, cnt i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hi) (cnt a + 1) cnt
  rw [heq]
  omega

/-- Helper proving `MidWF` whenever a selected group `st.groups[gIdx]` transitions via any
`GroupStepOutcome`. -/
private lemma midWF_of_groupStepOutcome {n : ℕ} {st : AdvState n} (hst : st.WF)
    (hlt : st.stepCount < Q n) {a : Fin n} {gIdx : ℕ} (hgIdx : gIdx < st.groups.length)
    (ha_mem : a ∈ (st.groups[gIdx]'hgIdx).members)
    {grp' : GroupState n} {nextName' : ℕ} {optTau : Option TransferRecord} {pt : ℝ}
    (hpt_cake : pt ∈ Cake)
    (ho : GroupStepOutcome st.stepCount st.nextName st.blockGrid st.buyerPoints
      st.allGrid (st.transfers.map TransferRecord.amount)
      (st.groups[gIdx]'hgIdx) a grp' nextName' optTau pt) :
    MidWF
      { st with
        stepCount := st.stepCount + 1
        allGrid := insert pt st.allGrid
        buyerPoints := Function.update st.buyerPoints a (insert pt (st.buyerPoints a))
        blockCounts := Function.update st.blockCounts a (st.blockCounts a + 1)
        groups := st.groups.set gIdx grp'
        nextName := nextName'
        transfers := appendOptTransfer st.transfers optTau } := by
  let grp := st.groups[gIdx]'hgIdx
  have hgrp_mem : grp ∈ st.groups := List.getElem_mem hgIdx
  have hgrp_idx : grp.groupIdx = gIdx + 1 := hst.groups_idx gIdx hgIdx
  have hnext_le : st.nextName ≤ nextName' := by
    rcases ho.tau_spec with ⟨_, hnn, _, _⟩ | ⟨_, _, hnn, _⟩ <;> omega
  let bp' := Function.update st.buyerPoints a (insert pt (st.buyerPoints a))
  let cnt' := Function.update st.blockCounts a (st.blockCounts a + 1)
  let groups' := st.groups.set gIdx grp'
  let transfers' := appendOptTransfer st.transfers optTau
  have hlen_groups' : groups'.length = st.groups.length := List.length_set
  have ha_not_other : ∀ j : ℕ, (hj : j < st.groups.length) → j ≠ gIdx →
      a ∉ (st.groups[j]'hj).members := by
    intro j hj hne hmem_j
    exact Finset.disjoint_left.mp (hst.groups_disjoint gIdx j hgIdx hj hne.symm) ha_mem hmem_j
  refine
    { hn := hst.hn
      stepCount_pos := Nat.succ_pos _
      stepCount_le_Q := hlt
      allGrid_isGrid := hst.allGrid_isGrid.insert hpt_cake
      allGrid_card_le :=
        (Finset.card_insert_le pt st.allGrid).trans (Nat.add_le_add_right hst.allGrid_card_le 1)
      blockGrid_zero := hst.blockGrid_zero
      blockGrid_isGrid := hst.blockGrid_isGrid
      blockGrid_mono := fun g hg1 hgl => hst.blockGrid_mono g hg1 (hlen_groups' ▸ hgl)
      blockGrid_subset_allGrid := fun g hgl =>
        (hst.blockGrid_subset_allGrid g (hlen_groups' ▸ hgl)).trans (Finset.subset_insert _ _)
      buyerPoints_subset_allGrid := by
        intro i
        dsimp only [bp']
        by_cases hia : i = a
        · subst hia
          rw [Function.update_self]
          exact Finset.insert_subset_insert pt (hst.buyerPoints_subset_allGrid i)
        · rw [Function.update_of_ne hia]
          exact (hst.buyerPoints_subset_allGrid i).trans (Finset.subset_insert _ _)
      groups_length_prev := by
        simp [hst.groups_length]
      sum_blockCounts_prev := by
        dsimp only
        rw [Nat.add_sub_cancel, sum_update_succ, hst.sum_blockCounts]
      sdiff_buyerPoints_card_le := by
        intro i
        dsimp only [bp', cnt']
        rw [hlen_groups']
        by_cases hia : i = a
        · subst hia
          rw [Function.update_self, Function.update_self]
          exact (sdiff_insert_card_le _ _ pt).trans
            (Nat.add_le_add_right (hst.sdiff_buyerPoints_card_le i) 1)
        · rw [Function.update_of_ne hia, Function.update_of_ne hia]
          exact hst.sdiff_buyerPoints_card_le i
      groups_idx := by
        intro i hi
        have hi0 : i < st.groups.length := hlen_groups' ▸ hi
        dsimp only [groups']
        rw [List.getElem_set]
        split_ifs with heq
        · subst heq
          rw [ho.groupIdx_eq, hst.groups_idx gIdx hgIdx]
        · exact hst.groups_idx i hi0
      groups_wf := by
        intro g hmem
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
        have hi0 : i < st.groups.length := hlen_groups' ▸ hi
        dsimp only [groups']
        rw [List.getElem_set]
        split_ifs with heq
        · subst heq
          exact ho.wf'
        · have hne : i ≠ gIdx := fun h => heq h.symm
          refine (hst.groups_wf _ (List.getElem_mem hi0)).mono_step hnext_le rfl ?_
          intro m hm
          have hma : m ≠ a := fun h => ha_not_other i hi0 hne (h ▸ hm)
          rw [Function.update_of_ne hma]
          exact (hst.groups_wf _ (List.getElem_mem hi0)).member_points_subset_grid m hm
      groups_grid_subset_allGrid := by
        intro g hmem
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
        have hi0 : i < st.groups.length := hlen_groups' ▸ hi
        dsimp only [groups']
        rw [List.getElem_set]
        split_ifs with heq
        · subst heq
          exact ho.grid_subset.trans
            (Finset.insert_subset_insert pt (hst.groups_grid_subset_allGrid grp hgrp_mem))
        · exact (hst.groups_grid_subset_allGrid _ (List.getElem_mem hi0)).trans
            (Finset.subset_insert _ _)
      groups_disjoint := by
        intro i j hi hj hne
        have hi0 : i < st.groups.length := hlen_groups' ▸ hi
        have hj0 : j < st.groups.length := hlen_groups' ▸ hj
        have hmem_eq : ∀ (r : ℕ) (hr : r < groups'.length),
            (groups'[r]'hr).members = (st.groups[r]'(hlen_groups' ▸ hr)).members := by
          intro r hr
          dsimp only [groups']
          rw [List.getElem_set]
          split_ifs with heq
          · subst heq; exact ho.members_finset_eq
          · rfl
        rw [hmem_eq i hi, hmem_eq j hj]
        exact hst.groups_disjoint i j hi0 hj0 hne
      groups_names_disjoint := by
        intro i j hi hj hne
        have hi0 : i < st.groups.length := hlen_groups' ▸ hi
        have hj0 : j < st.groups.length := hlen_groups' ▸ hj
        have hsub_names : ∀ (r : ℕ) (hr : r < groups'.length) (nm : ℕ),
            nm ∈ ((groups'[r]'hr).cells.map GroupCell.name).toFinset →
            (r = gIdx ∧ nm = st.nextName) ∨
              nm ∈ ((st.groups[r]'(hlen_groups' ▸ hr)).cells.map GroupCell.name).toFinset := by
          intro r hr nm hnm
          rw [List.mem_toFinset] at hnm ⊢
          dsimp only [groups'] at hnm
          rw [List.getElem_set] at hnm
          split_ifs at hnm with heq
          · subst heq
            rcases ho.tau_spec with ⟨_, _, _, hcells⟩ | ⟨τ, _, _, _, hnm_iff, _⟩
            · rw [hcells] at hnm; exact Or.inr hnm
            · rcases hnm_iff nm hnm with rfl | hold
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr hold
          · exact Or.inr hnm
        rw [Finset.disjoint_left]
        intro nm hnmi hnmj
        rcases hsub_names i hi nm hnmi with ⟨rfl, rfl⟩ | hold_i
        · rcases hsub_names j hj st.nextName hnmj with ⟨rfl, _⟩ | hold_j
          · exact hne rfl
          · rw [List.mem_toFinset, List.mem_map] at hold_j
            obtain ⟨c, hc, hceq⟩ := hold_j
            have hlt_nm := (hst.groups_wf _ (List.getElem_mem hj0)).cells_names_lt c hc
            omega
        · rcases hsub_names j hj nm hnmj with ⟨rfl, rfl⟩ | hold_j
          · rw [List.mem_toFinset, List.mem_map] at hold_i
            obtain ⟨c, hc, hceq⟩ := hold_i
            have hlt_nm := (hst.groups_wf _ (List.getElem_mem hi0)).cells_names_lt c hc
            omega
          · exact Finset.disjoint_left.mp
              (hst.groups_names_disjoint i j hi0 hj0 hne) hold_i hold_j
      unselected_disjoint := by
        intro g hmem
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
        have hi0 : i < st.groups.length := hlen_groups' ▸ hi
        dsimp only [groups']
        rw [List.getElem_set]
        split_ifs with heq
        · subst heq
          rw [ho.members_finset_eq]
          exact hst.unselected_disjoint grp hgrp_mem
        · exact hst.unselected_disjoint _ (List.getElem_mem hi0)
      buyers_cover := by
        intro b
        rcases hst.buyers_cover b with hb | ⟨g, hg, hbm⟩
        · exact Or.inl hb
        · right
          obtain ⟨i, hi0, rfl⟩ := List.mem_iff_getElem.mp hg
          have hi : i < groups'.length := hlen_groups'.symm ▸ hi0
          refine ⟨groups'[i]'hi, List.getElem_mem hi, ?_⟩
          dsimp only [groups']
          rw [List.getElem_set]
          split_ifs with heq
          · subst heq; rwa [ho.members_finset_eq]
          · exact hbm
      group_transfers_eq_filter := by
        intro g hmem
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
        have hi0 : i < st.groups.length := hlen_groups' ▸ hi
        dsimp only [groups', transfers']
        rw [List.getElem_set]
        rcases ho.tau_spec with ⟨hopt, _, htr, _⟩ | ⟨τ, hopt, _, htr, _, _, hτ_grp, _⟩
        · rw [hopt]
          dsimp only [appendOptTransfer]
          split_ifs with heq
          · subst heq
            rw [htr, ho.groupIdx_eq]
            exact hst.group_transfers_eq_filter grp hgrp_mem
          · exact hst.group_transfers_eq_filter _ (List.getElem_mem hi0)
        · rw [hopt]
          dsimp only [appendOptTransfer]
          rw [List.filter_append, List.filter_singleton]
          split_ifs with heq
          · subst heq
            have hfilt0 := hst.group_transfers_eq_filter (st.groups[gIdx]'hgIdx) hgrp_mem
            simp [htr, ho.groupIdx_eq, hτ_grp, hfilt0]
          · have hne_idx : τ.group ≠ (st.groups[i]'hi0).groupIdx := by
              rw [hτ_grp, hgrp_idx, hst.groups_idx i hi0]
              omega
            simp [hne_idx, hst.group_transfers_eq_filter _ (List.getElem_mem hi0)]
      transfers_length_le := by
        dsimp only [transfers']
        rcases ho.tau_spec with ⟨hopt, _⟩ | ⟨τ, hopt, _⟩
        · rw [hopt]; dsimp only [appendOptTransfer]; exact le_trans hst.transfers_length_le (Nat.le_succ _)
        · rw [hopt]; dsimp only [appendOptTransfer]
          rw [List.length_append, List.length_singleton]
          exact Nat.succ_le_succ hst.transfers_length_le
      transfers_time_sorted := by
        dsimp only [transfers']
        rcases ho.tau_spec with ⟨hopt, _⟩ | ⟨τ, hopt, _, _, _, hτ_time, _⟩
        · rw [hopt]; dsimp only [appendOptTransfer]; exact hst.transfers_time_sorted
        · rw [hopt]; dsimp only [appendOptTransfer]
          rw [List.map_append, List.map_singleton, List.sortedLT_iff_pairwise,
              List.pairwise_append]
          refine ⟨hst.transfers_time_sorted.pairwise, List.pairwise_singleton _ _, ?_⟩
          intro t₁ ht₁ t₂ ht₂
          rw [List.mem_singleton] at ht₂
          subst ht₂
          obtain ⟨τ₁, hτ₁, rfl⟩ := List.mem_map.mp ht₁
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ₁
          have hle := (hst.transfers_spec j hj).2.1
          rw [hτ_time]
          omega
      transfers_recip_nodup := by
        dsimp only [transfers']
        rcases ho.tau_spec with ⟨hopt, _⟩ | ⟨τ, hopt, _, _, _, _, _, hτ_recip, _⟩
        · rw [hopt]; dsimp only [appendOptTransfer]; exact hst.transfers_recip_nodup
        · rw [hopt]; dsimp only [appendOptTransfer]
          rw [List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨hst.transfers_recip_nodup, List.nodup_singleton _, ?_⟩
          intro nm₁ hnm₁ nm₂ hnm₂ heq
          rw [List.mem_singleton] at hnm₂
          rw [hnm₂] at heq
          obtain ⟨τ₁, hτ₁, hrec₁⟩ := List.mem_map.mp hnm₁
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ₁
          have hlt_rec := (hst.transfers_spec j hj).2.2.2.2.2.1
          rw [hrec₁, heq, hτ_recip] at hlt_rec
          exact Nat.lt_irrefl _ hlt_rec
      transfers_spec := by
        intro j hj
        dsimp only [transfers', groups'] at hj ⊢
        rw [hlen_groups']
        rcases ho.tau_spec with ⟨hopt, hnn, _⟩ |
          ⟨τ, hopt, hnn, _, _, hτ_time, hτ_grp, hτ_rec, hτ_P, hτ_X, hτ_hs,
           hτ_s, hτ_amt, hτ_nlpos, hτ_nl1, hτ_nl2⟩
        · simp only [hopt, appendOptTransfer] at hj ⊢
          have hs := hst.transfers_spec j hj
          refine ⟨hs.1, le_trans hs.2.1 (Nat.le_succ _), hs.2.2.1, hs.2.2.2.1,
            hs.2.2.2.2.1, lt_of_lt_of_le hs.2.2.2.2.2.1 (by omega),
            hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1.trans (Finset.subset_insert _ _),
            hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1,
            hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        · simp only [hopt, appendOptTransfer] at hj ⊢
          rw [List.length_append, List.length_singleton] at hj
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj_old | rfl
          · rw [List.getElem_append_left hj_old]
            have hs := hst.transfers_spec j hj_old
            have htake_eq : (st.transfers ++ [τ]).take j = st.transfers.take j :=
              List.take_append_of_le_length (le_of_lt hj_old)
            refine ⟨hs.1, le_trans hs.2.1 (Nat.le_succ _), hs.2.2.1, hs.2.2.2.1,
              hs.2.2.2.2.1, lt_trans hs.2.2.2.2.2.1 (by omega),
              hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1.trans (Finset.subset_insert _ _),
              hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1,
              by rw [htake_eq]; exact hs.2.2.2.2.2.2.2.2.2.2.2.1,
              hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
          · have hget_last : (st.transfers ++ [τ])[st.transfers.length]'
                (by simp) = τ := by simp
            rw [hget_last]
            have hg1 : 1 ≤ grp.groupIdx := by rw [hgrp_idx]; omega
            have hgle : grp.groupIdx ≤ st.groups.length := by rw [hgrp_idx]; omega
            have hgk_mul : grp.groupIdx * (k n) ^ 2 ≤ st.stepCount := by
              have hdiv : grp.groupIdx ≤ st.stepCount / (k n) ^ 2 := by
                rwa [← hst.groups_length]
              have hk2_pos : 0 < (k n) ^ 2 := Nat.pow_pos (k_pos hst.hn)
              exact (Nat.le_div_iff_mul_le hk2_pos).mp hdiv
            have hbg_sub : ∀ i : ℕ, i * (k n) ^ 2 < τ.time → st.blockGrid i ⊆ τ.P_before := by
              intro i hi_lt
              rw [hτ_time] at hi_lt
              have hi_mul : i * (k n) ^ 2 ≤ st.stepCount := by omega
              have hk2_pos : 0 < (k n) ^ 2 := Nat.pow_pos (k_pos hst.hn)
              have hi_le : i ≤ st.groups.length := by
                rw [hst.groups_length]
                exact (Nat.le_div_iff_mul_le hk2_pos).mpr hi_mul
              rw [hτ_P]
              exact hst.blockGrid_subset_allGrid i hi_le
            have htake_all : (st.transfers ++ [τ]).take st.transfers.length = st.transfers := by
              simp
            dsimp only [grp] at hgrp_idx hg1 hgle hgk_mul
            refine ⟨by omega, by omega, by omega, by omega,
              by rw [hτ_grp, hτ_time]; exact Nat.lt_succ_of_le hgk_mul, by omega,
              hτ_P ▸ hst.allGrid_isGrid,
              by rw [hτ_P]; exact Finset.subset_insert _ _,
              by rw [hτ_P, hτ_time]; exact hst.allGrid_card_le,
              hbg_sub,
              by rw [hτ_X, hτ_P],
              by rw [htake_all]; exact hτ_hs,
              hτ_s,
              by rw [hτ_grp]; exact hτ_amt,
              hτ_nlpos,
              hτ_nl1,
              by rw [hτ_grp]; exact hτ_nl2⟩ }

lemma advQueryStep_midWF {n : ℕ} {st : AdvState n} (hst : st.WF)
    {q : PrefixQuery n} (hq : q.Valid) (hlt : st.stepCount < Q n) :
    MidWF (advQueryStep st q).1 := by
  unfold advQueryStep
  dsimp only
  cases hfind : findGroupIdx? st.groups q.buyer with
  | none =>
      have ha_not : ∀ grp ∈ st.groups, q.buyer ∉ grp.members :=
        (findGroupIdx?_eq_none_iff st.groups q.buyer).mp hfind
      have hunselected :
          ∀ (a : Fin n) (x : ℝ), x ∈ Cake → (∀ grp ∈ st.groups, a ∉ grp.members) →
            MidWF
              { st with
                stepCount := st.stepCount + 1
                allGrid := insert x st.allGrid
                buyerPoints := Function.update st.buyerPoints a (insert x (st.buyerPoints a))
                blockCounts := Function.update st.blockCounts a (st.blockCounts a + 1) } := by
        intro a x hx_cake ha_not'
        refine
          { hn := hst.hn
            stepCount_pos := Nat.succ_pos _
            stepCount_le_Q := hlt
            allGrid_isGrid := hst.allGrid_isGrid.insert hx_cake
            allGrid_card_le := by
              dsimp only
              exact (Finset.card_insert_le x st.allGrid).trans
                (Nat.add_le_add_right hst.allGrid_card_le 1)
            blockGrid_zero := hst.blockGrid_zero
            blockGrid_isGrid := hst.blockGrid_isGrid
            blockGrid_mono := hst.blockGrid_mono
            blockGrid_subset_allGrid := fun g hgl =>
              (hst.blockGrid_subset_allGrid g hgl).trans (Finset.subset_insert _ _)
            buyerPoints_subset_allGrid := by
              intro i
              dsimp only
              by_cases hia : i = a
              · subst hia
                rw [Function.update_self]
                exact Finset.insert_subset_insert x (hst.buyerPoints_subset_allGrid i)
              · rw [Function.update_of_ne hia]
                exact (hst.buyerPoints_subset_allGrid i).trans (Finset.subset_insert _ _)
            groups_length_prev := by simp [hst.groups_length]
            sum_blockCounts_prev := by
              dsimp only
              rw [Nat.add_sub_cancel, sum_update_succ, hst.sum_blockCounts]
            sdiff_buyerPoints_card_le := by
              intro i
              dsimp only
              by_cases hia : i = a
              · subst hia
                rw [Function.update_self, Function.update_self]
                exact (sdiff_insert_card_le _ _ x).trans
                  (Nat.add_le_add_right (hst.sdiff_buyerPoints_card_le i) 1)
              · rw [Function.update_of_ne hia, Function.update_of_ne hia]
                exact hst.sdiff_buyerPoints_card_le i
            groups_idx := hst.groups_idx
            groups_wf := by
              intro grp hgrp
              dsimp only at hgrp ⊢
              refine (hst.groups_wf grp hgrp).mono_step le_rfl rfl ?_
              intro m hm
              have hne : m ≠ a := fun h => ha_not' grp hgrp (h ▸ hm)
              rw [Function.update_of_ne hne]
              exact (hst.groups_wf grp hgrp).member_points_subset_grid m hm
            groups_grid_subset_allGrid := fun grp hgrp =>
              (hst.groups_grid_subset_allGrid grp hgrp).trans (Finset.subset_insert _ _)
            groups_disjoint := hst.groups_disjoint
            groups_names_disjoint := hst.groups_names_disjoint
            unselected_disjoint := hst.unselected_disjoint
            buyers_cover := hst.buyers_cover
            group_transfers_eq_filter := hst.group_transfers_eq_filter
            transfers_length_le := le_trans hst.transfers_length_le (Nat.le_succ _)
            transfers_time_sorted := hst.transfers_time_sorted
            transfers_recip_nodup := hst.transfers_recip_nodup
            transfers_spec := by
              intro j hj
              have hs := hst.transfers_spec j hj
              exact ⟨hs.1, le_trans hs.2.1 (Nat.le_succ _), hs.2.2.1, hs.2.2.2.1,
                hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
                hs.2.2.2.2.2.2.2.1.trans (Finset.subset_insert _ _),
                hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1,
                hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ }
      cases q with
      | eval a x => exact hunselected a x hq ha_not
      | inv a target => exact hunselected a target hq ha_not
  | some gIdx =>
      obtain ⟨hgIdx, ha_mem⟩ :=
        (findGroupIdx?_eq_some_iff hst.groups_disjoint q.buyer gIdx).mp hfind
      simp only [hgIdx, ↓reduceDIte]
      have hX_card : (gridShortfalls n st.allGrid).card ≤ 2 ^ (Q n + 1) :=
        hst.card_gridShortfalls_allGrid_le
      have hhs_len : (st.transfers.map TransferRecord.amount).length ≤ Q n := by
        rw [List.length_map]
        exact hst.transfers_length_le.trans hst.stepCount_le_Q
      have hgk : (st.groups[gIdx]'hgIdx).groupIdx ≤ k n := by
        rw [hst.groups_idx gIdx hgIdx]
        have hlen := hst.numSelectedGroups_le_k
        unfold AdvState.numSelectedGroups at hlen
        omega
      have hwf_grp := hst.groups_wf _ (List.getElem_mem hgIdx)
      cases q with
      | eval a x =>
          dsimp [PrefixQuery.buyer, PrefixQuery.Valid] at ha_mem hq ⊢
          obtain ⟨ho, _, _⟩ :=
            groupEvalStep_spec hst.hn hlt hX_card hhs_len hgk hwf_grp ha_mem hq
          exact midWF_of_groupStepOutcome hst hlt hgIdx ha_mem hq ho
      | inv a target =>
          dsimp [PrefixQuery.buyer, PrefixQuery.Valid] at ha_mem hq ⊢
          obtain ⟨ho, hpt_cake, _⟩ :=
            groupInvStep_spec hst.hn hlt hX_card hhs_len hgk hwf_grp ha_mem hq
          exact midWF_of_groupStepOutcome hst hlt hgIdx ha_mem hpt_cake ho

private lemma midWF_unselected_card {n : ℕ} {st : AdvState n} (hm : MidWF st) :
    st.unselected.card = n - 5 * st.groups.length := by
  let S : Finset (Fin n) :=
    (Finset.range st.groups.length).biUnion fun i =>
      if hi : i < st.groups.length then (st.groups[i]'hi).members else ∅
  have hS_card : S.card = 5 * st.groups.length := by
    rw [Finset.card_biUnion]
    · have hsum :
          (∑ i ∈ Finset.range st.groups.length,
            (if hi : i < st.groups.length then (st.groups[i]'hi).members else ∅).card) =
          ∑ _i ∈ Finset.range st.groups.length, 5 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hlt : i < st.groups.length := Finset.mem_range.mp hi
        simp only [hlt, ↓reduceDIte]
        exact GroupState.members_card_of_nodup
          (hm.groups_wf _ (List.getElem_mem hlt)).members_nodup
      rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    · intro i hi j hj hne
      have hi' : i < st.groups.length := Finset.mem_range.mp hi
      have hj' : j < st.groups.length := Finset.mem_range.mp hj
      dsimp only [Function.onFun]
      simp only [hi', hj', ↓reduceDIte]
      exact hm.groups_disjoint i j hi' hj' hne
  have hdisj : Disjoint st.unselected S := by
    rw [Finset.disjoint_left]
    intro a ha hS
    rw [Finset.mem_biUnion] at hS
    obtain ⟨i, hi, hmem⟩ := hS
    have hi' : i < st.groups.length := Finset.mem_range.mp hi
    simp only [hi', ↓reduceDIte] at hmem
    exact Finset.disjoint_left.mp (hm.unselected_disjoint _ (List.getElem_mem hi')) ha hmem
  have hunion : st.unselected ∪ S = Finset.univ := by
    ext a
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases hm.buyers_cover a with ha | ⟨grp, hgrp, hmem⟩
    · exact Or.inl ha
    · right
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgrp
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
      change a ∈ (if h : i < st.groups.length then (st.groups[i]'h).members else ∅)
      simp only [hi, ↓reduceDIte]
      exact hmem
  have htot : st.unselected.card + S.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega

private lemma list_eq_five_elems {α : Type*} (L : List α) (h5 : L.length = 5) :
    [L[0]'(by omega), L[1]'(by omega), L[2]'(by omega), L[3]'(by omega), L[4]'(by omega)] = L := by
  rcases L with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;>
    simp at h5 ⊢

lemma maybeSelectGroup_wf {n : ℕ} {stMid : AdvState n} (hm : MidWF stMid) :
    (maybeSelectGroup stMid).WF := by
  let K := (k n) ^ 2
  have hk_pos : 0 < k n := k_pos hm.hn
  have hK_pos : 0 < K := Nat.pow_pos hk_pos
  let m := stMid.stepCount - 1
  have hm_succ : stMid.stepCount = m + 1 := by
    have := hm.stepCount_pos; omega
  have hrem_lt : m % K < K := Nat.mod_lt m hK_pos
  have hm_decomp : m = K * (m / K) + m % K := (Nat.div_add_mod m K).symm
  unfold maybeSelectGroup
  by_cases hmod : stMid.stepCount % K = 0
  · -- End of block `g_new = stMid.groups.length + 1`: select 5 least-queried unselected buyers!
    have hrem_eq : m % K + 1 = K := by
      by_contra hne
      have hlt_K : m % K + 1 < K := by omega
      have hcalc : (m + 1) % K = m % K + 1 := by
        have h1 : m + 1 = (m % K + 1) + K * (m / K) := by omega
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_K]
      rw [← hm_succ, hmod] at hcalc
      omega
    have hdiv_succ : stMid.stepCount / K = m / K + 1 := by
      have h1 : stMid.stepCount = K * (m / K + 1) := by
        rw [hm_succ, Nat.mul_add, Nat.mul_one]
        omega
      rw [h1, Nat.mul_div_right _ hK_pos]
    let g_new := stMid.groups.length + 1
    have hg_new_div : stMid.stepCount / K = g_new := by
      dsimp only [g_new, m]
      rw [hm.groups_length_prev]
      exact hdiv_succ
    have hg_new_1 : 1 ≤ g_new := Nat.succ_pos _
    have hg_new_le_k : g_new ≤ k n := by
      have hstep_eq : stMid.stepCount = K * g_new := by
        have h1 : stMid.stepCount = K * (m / K + 1) := by
          rw [hm_succ, Nat.mul_add, Nat.mul_one]; omega
        have h2 : g_new = m / K + 1 := by
          dsimp only [g_new, m]; rw [hm.groups_length_prev]
        rw [h2, h1]
      have hQ_le : K * g_new ≤ K * k n := by
        rw [← hstep_eq, Nat.mul_comm K (k n), ← Q_eq_k_mul_k_sq]
        exact hm.stepCount_le_Q
      exact Nat.le_of_mul_le_mul_left hQ_le hK_pos
    have hunsel_card : stMid.unselected.card = n - 5 * (g_new - 1) := by
      simpa [g_new] using midWF_unselected_card hm
    have helig : 5 * k n ≤ stMid.unselected.card := by
      rw [hunsel_card]
      exact five_mul_k_le_sub_five_mul hg_new_1 hg_new_le_k
    have h5_card : 5 ≤ stMid.unselected.card := by omega
    have hL_len : (selectFiveList stMid.blockCounts stMid.unselected).length = 5 :=
      selectFiveList_length stMid.blockCounts h5_card
    have h5_L : 5 ≤ (selectFiveList stMid.blockCounts stMid.unselected).length := by omega
    simp only [K] at hmod
    simp only [hmod, h5_L, ↓reduceIte, ↓reduceDIte]
    unfold selectGroupNow
    dsimp only
    let L := selectFiveList stMid.blockCounts stMid.unselected
    let sel := selectFive stMid.blockCounts stMid.unselected
    let initG := stMid.blockGrid (g_new - 1) ∪ sel.biUnion stMid.buyerPoints
    let icells := initCellsOfGrid initG stMid.nextName
    let newGrp : GroupState n :=
      { groupIdx := g_new
        p1 := L[0]'(Nat.lt_of_lt_of_le (by decide) h5_L)
        p2 := L[1]'(Nat.lt_of_lt_of_le (by decide) h5_L)
        m1 := L[2]'(Nat.lt_of_lt_of_le (by decide) h5_L)
        m2 := L[3]'(Nat.lt_of_lt_of_le (by decide) h5_L)
        obs := L[4]'(Nat.lt_of_lt_of_le (by decide) h5_L)
        initGrid := initG, initCells := icells, cells := icells, transfers := [] }
    let bg' := Function.update stMid.blockGrid g_new stMid.allGrid
    have hnew_memberList : newGrp.memberList = L :=
      list_eq_five_elems L hL_len
    have hnew_nodup : newGrp.memberList.Nodup := by
      rw [hnew_memberList]
      exact selectFiveList_nodup stMid.blockCounts stMid.unselected
    have hnew_members : newGrp.members = sel := by
      dsimp only [GroupState.members, sel]
      unfold selectFive
      rw [hnew_memberList]
    have hsel_sub : sel ⊆ stMid.unselected :=
      selectFive_subset stMid.blockCounts stMid.unselected
    have hinitG_isGrid : IsGrid initG := by
      refine (hm.blockGrid_isGrid (g_new - 1)).union ?_
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨j, _, hxj⟩ := hx
      exact hm.allGrid_isGrid.subset_cake x (hm.buyerPoints_subset_allGrid j hxj)
    have hinitG_sub_all : initG ⊆ stMid.allGrid := by
      refine Finset.union_subset (hm.blockGrid_subset_allGrid (g_new - 1) (by omega)) ?_
      exact Finset.biUnion_subset.mpr fun j _ => hm.buyerPoints_subset_allGrid j
    have hcnt_sum_le : ∑ i ∈ stMid.unselected, stMid.blockCounts i ≤ (k n) ^ 2 := by
      calc ∑ i ∈ stMid.unselected, stMid.blockCounts i
          ≤ ∑ i : Fin n, stMid.blockCounts i :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = m % K + 1 := hm.sum_blockCounts_prev
        _ = (k n) ^ 2 := hrem_eq
    have hsel_sum_le : ∑ i ∈ sel, stMid.blockCounts i ≤ k n :=
      selectFive_sum_le_k hm.hn stMid.blockCounts helig hcnt_sum_le
    have hfew : (initG \ stMid.blockGrid (g_new - 1)).card ≤ k n := by
      have hsdiff_eq :
          initG \ stMid.blockGrid (g_new - 1) =
            sel.biUnion (fun i => stMid.buyerPoints i \ stMid.blockGrid stMid.groups.length) := by
        ext x
        simp only [initG, g_new, Nat.add_sub_cancel, Finset.mem_sdiff, Finset.mem_union,
          Finset.mem_biUnion]
        constructor
        · rintro ⟨h1 | ⟨i, hi, hxi⟩, hnot⟩
          · exact absurd h1 hnot
          · exact ⟨i, hi, hxi, hnot⟩
        · rintro ⟨i, hi, hxi, hnot⟩
          exact ⟨Or.inr ⟨i, hi, hxi⟩, hnot⟩
      rw [hsdiff_eq]
      calc (sel.biUnion (fun i => stMid.buyerPoints i \ stMid.blockGrid stMid.groups.length)).card
          ≤ ∑ i ∈ sel, (stMid.buyerPoints i \ stMid.blockGrid stMid.groups.length).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ i ∈ sel, stMid.blockCounts i :=
            Finset.sum_le_sum fun i _ => hm.sdiff_buyerPoints_card_le i
        _ ≤ k n := hsel_sum_le
    have hbg'_lt : ∀ j < g_new, bg' j = stMid.blockGrid j := by
      intro j hj
      exact Function.update_of_ne (ne_of_lt hj) stMid.allGrid stMid.blockGrid
    have hnew_grid : newGrp.grid = initG :=
      cellGrid_initCellsOfGrid hinitG_isGrid stMid.nextName
    have hnew_wf :
        newGrp.WF stMid.stepCount (stMid.nextName + numCells initG) bg' stMid.buyerPoints := by
      have hbg_prev : bg' (newGrp.groupIdx - 1) = stMid.blockGrid (g_new - 1) :=
        hbg'_lt (g_new - 1) (by omega)
      refine
        { members_nodup := hnew_nodup
          initGrid_isGrid := hinitG_isGrid
          blockGrid_prev_subset_initGrid := by
            rw [hbg_prev]; exact Finset.subset_union_left
          initGrid_sdiff_card_le := by
            rw [hbg_prev]; exact hfew
          initGrid_subset_blockGrid := by
            dsimp only [newGrp, bg']
            rw [Function.update_self]
            exact hinitG_sub_all
          initCells_wf := cellsWF_initCellsOfGrid hinitG_isGrid stMid.nextName
          initCells_grid := hnew_grid
          initCells_bal_zero := fun _ hc => initCellsOfGrid_bal_zero hc
          initCells_names_nodup := initCellsOfGrid_names_nodup initG stMid.nextName
          cells_wf := cellsWF_initCellsOfGrid hinitG_isGrid stMid.nextName
          initGrid_subset_grid := by rw [hnew_grid]
          member_points_subset_grid := by
            intro a ha
            rw [hnew_grid]
            rw [hnew_members] at ha
            exact (Finset.subset_biUnion_of_mem stMid.buyerPoints ha).trans
              Finset.subset_union_right
          cells_names_nodup := initCellsOfGrid_names_nodup initG stMid.nextName
          cells_names_lt := fun _ hc => (initCellsOfGrid_name_bounds hc).2
          init_names_persist := fun c hc => List.mem_map_of_mem hc
          bal_sum_zero := initCellsOfGrid_bal_sum_zero initG stMid.nextName
          bal_ratio_le := by
            intro c hc
            rw [initCellsOfGrid_bal_zero hc]
            simp [ratioBound_nonneg]
          transfers_names_persist := by intro τ hτ; simp [newGrp] at hτ
          len_linear := fun _ => by simp [newGrp]
          bal_linear := fun f => by
            have hzero : ∀ c ∈ newGrp.cells, f c.name * c.bal = 0 := by
              intro c hc
              rw [initCellsOfGrid_bal_zero hc, mul_zero]
            rw [List.sum_eq_zero]
            · simp [newGrp]
            · intro x hx
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
              exact hzero c hc }
    refine
      { hn := hm.hn
        stepCount_le_Q := hm.stepCount_le_Q
        allGrid_isGrid := hm.allGrid_isGrid
        allGrid_card_le := hm.allGrid_card_le
        blockGrid_zero := by
          dsimp only
          rw [Function.update_of_ne (by omega), hm.blockGrid_zero]
        blockGrid_isGrid := by
          intro g
          dsimp only
          by_cases hgg : g = g_new
          · subst hgg; rw [Function.update_self]; exact hm.allGrid_isGrid
          · rw [Function.update_of_ne hgg]; exact hm.blockGrid_isGrid g
        blockGrid_mono := by
          intro g hg1 hgl
          dsimp only at hgl ⊢
          rw [List.length_append, List.length_singleton] at hgl
          rcases lt_or_eq_of_le hgl with hlt_g | rfl
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hm.blockGrid_mono g hg1 (by omega)
          · rw [Function.update_of_ne (by omega), Function.update_self]
            exact hm.blockGrid_subset_allGrid stMid.groups.length le_rfl
        blockGrid_subset_allGrid := by
          intro g hgl
          dsimp only at hgl ⊢
          rw [List.length_append, List.length_singleton] at hgl
          rcases lt_or_eq_of_le hgl with hlt_g | rfl
          · rw [Function.update_of_ne (by omega)]
            exact hm.blockGrid_subset_allGrid g (by omega)
          · rw [Function.update_self]
        buyerPoints_subset_allGrid := hm.buyerPoints_subset_allGrid
        groups_length := by
          rw [List.length_append, List.length_singleton]
          exact hg_new_div.symm
        sum_blockCounts := by
          simp [hmod]
        sdiff_buyerPoints_card_le := by
          intro i
          dsimp only
          rw [List.length_append, List.length_singleton, Function.update_self,
              Finset.sdiff_eq_empty_iff_subset.mpr (hm.buyerPoints_subset_allGrid i)]
          simp
        groups_idx := by
          intro i hi
          rw [List.length_append, List.length_singleton] at hi
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi_old | rfl
          · rw [List.getElem_append_left hi_old]
            exact hm.groups_idx i hi_old
          · simp
        groups_wf := by
          intro grp hgrp
          rw [List.mem_append, List.mem_singleton] at hgrp
          rcases hgrp with hold | rfl
          · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hold
            have hwf0 := hm.groups_wf _ hold
            have hidx0 := hm.groups_idx i hi
            have hbg_eq : Function.update stMid.blockGrid (stMid.groups.length + 1) stMid.allGrid
                ((stMid.groups[i]'hi).groupIdx - 1) =
                stMid.blockGrid ((stMid.groups[i]'hi).groupIdx - 1) :=
              hbg'_lt _ (by rw [hidx0]; omega)
            have hbg_cur : Function.update stMid.blockGrid (stMid.groups.length + 1) stMid.allGrid
                (stMid.groups[i]'hi).groupIdx =
                stMid.blockGrid (stMid.groups[i]'hi).groupIdx :=
              hbg'_lt _ (by rw [hidx0]; omega)
            exact
              { members_nodup := hwf0.members_nodup
                initGrid_isGrid := hwf0.initGrid_isGrid
                blockGrid_prev_subset_initGrid := by
                  dsimp only
                  rw [hbg_eq]; exact hwf0.blockGrid_prev_subset_initGrid
                initGrid_sdiff_card_le := by
                  dsimp only
                  rw [hbg_eq]; exact hwf0.initGrid_sdiff_card_le
                initGrid_subset_blockGrid := by
                  dsimp only
                  rw [hbg_cur]; exact hwf0.initGrid_subset_blockGrid
                initCells_wf := hwf0.initCells_wf
                initCells_grid := hwf0.initCells_grid
                initCells_bal_zero := hwf0.initCells_bal_zero
                initCells_names_nodup := hwf0.initCells_names_nodup
                cells_wf := hwf0.cells_wf
                initGrid_subset_grid := hwf0.initGrid_subset_grid
                member_points_subset_grid := hwf0.member_points_subset_grid
                cells_names_nodup := hwf0.cells_names_nodup
                cells_names_lt := fun c hc =>
                  lt_of_lt_of_le (hwf0.cells_names_lt c hc) (Nat.le_add_right _ _)
                init_names_persist := hwf0.init_names_persist
                bal_sum_zero := hwf0.bal_sum_zero
                bal_ratio_le := hwf0.bal_ratio_le
                transfers_names_persist := hwf0.transfers_names_persist
                len_linear := hwf0.len_linear
                bal_linear := hwf0.bal_linear }
          · exact hnew_wf
        groups_grid_subset_allGrid := by
          intro grp hgrp
          rw [List.mem_append, List.mem_singleton] at hgrp
          rcases hgrp with hold | rfl
          · exact hm.groups_grid_subset_allGrid grp hold
          · rw [hnew_grid]; exact hinitG_sub_all
        groups_disjoint := by
          intro i j hi hj hne
          rw [List.length_append, List.length_singleton] at hi hj
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi_old | rfl <;>
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj_old | rfl
          · rw [List.getElem_append_left hi_old, List.getElem_append_left hj_old]
            exact hm.groups_disjoint i j hi_old hj_old hne
          · rw [List.getElem_append_left hi_old]
            simp only [List.getElem_append_right (le_refl stMid.groups.length),
              Nat.sub_self, List.getElem_cons_zero]
            rw [hnew_members]
            exact (hm.unselected_disjoint _ (List.getElem_mem hi_old)).symm.mono_right hsel_sub
          · rw [List.getElem_append_left hj_old]
            simp only [List.getElem_append_right (le_refl stMid.groups.length),
              Nat.sub_self, List.getElem_cons_zero]
            rw [hnew_members]
            exact (hm.unselected_disjoint _ (List.getElem_mem hj_old)).mono_left hsel_sub
          · exact absurd rfl hne
        groups_names_disjoint := by
          intro i j hi hj hne
          rw [List.length_append, List.length_singleton] at hi hj
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi_old | rfl <;>
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj_old | rfl
          · rw [List.getElem_append_left hi_old, List.getElem_append_left hj_old]
            exact hm.groups_names_disjoint i j hi_old hj_old hne
          · rw [List.getElem_append_left hi_old]
            simp only [List.getElem_append_right (le_refl stMid.groups.length),
              Nat.sub_self, List.getElem_cons_zero, Finset.disjoint_left]
            intro nm h1 h2
            rw [List.mem_toFinset, List.mem_map] at h1 h2
            obtain ⟨c1, hc1, rfl⟩ := h1
            obtain ⟨c2, hc2, heq⟩ := h2
            have hlt1 := (hm.groups_wf _ (List.getElem_mem hi_old)).cells_names_lt c1 hc1
            have hge2 := (initCellsOfGrid_name_bounds hc2).1
            omega
          · rw [List.getElem_append_left hj_old]
            simp only [List.getElem_append_right (le_refl stMid.groups.length),
              Nat.sub_self, List.getElem_cons_zero, Finset.disjoint_left]
            intro nm h1 h2
            rw [List.mem_toFinset, List.mem_map] at h1 h2
            obtain ⟨c1, hc1, rfl⟩ := h1
            obtain ⟨c2, hc2, heq⟩ := h2
            have hge1 := (initCellsOfGrid_name_bounds hc1).1
            have hlt2 := (hm.groups_wf _ (List.getElem_mem hj_old)).cells_names_lt c2 hc2
            omega
          · exact absurd rfl hne
        unselected_disjoint := by
          intro grp hgrp
          rw [List.mem_append, List.mem_singleton] at hgrp
          rcases hgrp with hold | rfl
          · exact (hm.unselected_disjoint grp hold).mono_left Finset.sdiff_subset
          · rw [hnew_members]
            exact Finset.sdiff_disjoint
        buyers_cover := by
          intro a
          rcases hm.buyers_cover a with ha_un | ⟨grp, hgrp, ham⟩
          · by_cases ha_sel : a ∈ sel
            · right
              refine ⟨newGrp, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
              rwa [hnew_members]
            · exact Or.inl (Finset.mem_sdiff.mpr ⟨ha_un, ha_sel⟩)
          · exact Or.inr ⟨grp, List.mem_append_left _ hgrp, ham⟩
        group_transfers_eq_filter := by
          intro grp hgrp
          rw [List.mem_append, List.mem_singleton] at hgrp
          rcases hgrp with hold | rfl
          · exact hm.group_transfers_eq_filter grp hold
          · symm
            rw [List.filter_eq_nil_iff]
            intro τ hτ
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
            have hg_le := (hm.transfers_spec j hj).2.2.2.1
            simp only [decide_eq_true_eq]
            omega
        transfers_length_le := hm.transfers_length_le
        transfers_time_sorted := hm.transfers_time_sorted
        transfers_recip_nodup := hm.transfers_recip_nodup
        transfers_spec := by
          intro idx hidx
          have hs := hm.transfers_spec idx hidx
          have hbg_sub : ∀ i : ℕ, i * (k n) ^ 2 < (stMid.transfers[idx]'hidx).time →
              bg' i ⊆ (stMid.transfers[idx]'hidx).P_before := by
            intro i hi_lt
            have hstep_eq : stMid.stepCount = g_new * (k n) ^ 2 := by
              have h1 : stMid.stepCount = K * (m / K + 1) := by
                rw [hm_succ, Nat.mul_add, Nat.mul_one]; omega
              have h2 : g_new = m / K + 1 := by
                dsimp only [g_new, m]; rw [hm.groups_length_prev]
              rw [h1, ← h2, Nat.mul_comm]
            have hi_lt_gnew : i < g_new := by
              have hlt_mul : i * (k n) ^ 2 < g_new * (k n) ^ 2 :=
                lt_of_lt_of_le hi_lt (hstep_eq ▸ hs.2.1)
              exact (Nat.mul_lt_mul_right hK_pos).mp hlt_mul
            rw [hbg'_lt i hi_lt_gnew]
            exact hs.2.2.2.2.2.2.2.2.2.1 i hi_lt
          refine ⟨hs.1, hs.2.1, hs.2.2.1,
            by rw [List.length_append, List.length_singleton]; exact le_trans hs.2.2.2.1 (Nat.le_succ _),
            hs.2.2.2.2.1,
            lt_of_lt_of_le hs.2.2.2.2.2.1 (Nat.le_add_right _ _),
            hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1,
            hbg_sub, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1,
            hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ }
  · -- Mid-block step: `stMid.stepCount % (k n)^2 ≠ 0`, so `maybeSelectGroup stMid = stMid`!
    have hrem_lt_K : m % K + 1 < K := by
      by_contra hge
      have heq_K : m % K + 1 = K := by omega
      have h1 : stMid.stepCount = K * (m / K + 1) := by
        rw [hm_succ, Nat.mul_add, Nat.mul_one]; omega
      have hmod0 : stMid.stepCount % K = 0 := by
        rw [h1, Nat.mul_mod_right]
      exact hmod hmod0
    have hmod_eq : stMid.stepCount % K = m % K + 1 := by
      have h1 : stMid.stepCount = (m % K + 1) + K * (m / K) := by omega
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt_K]
    have hdiv_eq : stMid.stepCount / K = m / K := by
      have h1 : stMid.stepCount = (m % K + 1) + K * (m / K) := by omega
      rw [h1, Nat.add_mul_div_left _ _ hK_pos, Nat.div_eq_of_lt hrem_lt_K, Nat.zero_add]
    simp only [K] at hmod
    simp only [hmod, ↓reduceIte]
    exact
      { hn := hm.hn
        stepCount_le_Q := hm.stepCount_le_Q
        allGrid_isGrid := hm.allGrid_isGrid
        allGrid_card_le := hm.allGrid_card_le
        blockGrid_zero := hm.blockGrid_zero
        blockGrid_isGrid := hm.blockGrid_isGrid
        blockGrid_mono := hm.blockGrid_mono
        blockGrid_subset_allGrid := hm.blockGrid_subset_allGrid
        buyerPoints_subset_allGrid := hm.buyerPoints_subset_allGrid
        groups_length := hm.groups_length_prev.trans hdiv_eq.symm
        sum_blockCounts := hm.sum_blockCounts_prev.trans hmod_eq.symm
        sdiff_buyerPoints_card_le := hm.sdiff_buyerPoints_card_le
        groups_idx := hm.groups_idx
        groups_wf := hm.groups_wf
        groups_grid_subset_allGrid := hm.groups_grid_subset_allGrid
        groups_disjoint := hm.groups_disjoint
        groups_names_disjoint := hm.groups_names_disjoint
        unselected_disjoint := hm.unselected_disjoint
        buyers_cover := hm.buyers_cover
        group_transfers_eq_filter := hm.group_transfers_eq_filter
        transfers_length_le := hm.transfers_length_le
        transfers_time_sorted := hm.transfers_time_sorted
        transfers_recip_nodup := hm.transfers_recip_nodup
        transfers_spec := hm.transfers_spec }

/-- **Adversary invariant preservation**: every valid prefix query within budget `Q n` preserves
all invariants of `AdvState.WF`. -/
theorem advStep_wf {n : ℕ} {st : AdvState n} (hst : st.WF)
    {q : PrefixQuery n} (hq : q.Valid) (hlt : st.stepCount < Q n) :
    (advStep st q).1.WF :=
  maybeSelectGroup_wf (advQueryStep_midWF hst hq hlt)

@[simp]
lemma maybeSelectGroup_stepCount {n : ℕ} (stMid : AdvState n) :
    (maybeSelectGroup stMid).stepCount = stMid.stepCount := by
  unfold maybeSelectGroup
  split_ifs <;> rfl

@[simp]
lemma maybeSelectGroup_buyerPoints {n : ℕ} (stMid : AdvState n) :
    (maybeSelectGroup stMid).buyerPoints = stMid.buyerPoints := by
  unfold maybeSelectGroup
  split_ifs <;> rfl

@[simp]
lemma maybeSelectGroup_allGrid {n : ℕ} (stMid : AdvState n) :
    (maybeSelectGroup stMid).allGrid = stMid.allGrid := by
  unfold maybeSelectGroup
  split_ifs <;> rfl

lemma advStep_stepCount {n : ℕ} (st : AdvState n) (q : PrefixQuery n) :
    (advStep st q).1.stepCount = st.stepCount + 1 := by
  unfold advStep
  rw [maybeSelectGroup_stepCount]
  unfold advQueryStep
  dsimp only
  cases findGroupIdx? st.groups q.buyer with
  | none => rfl
  | some idx =>
      dsimp only
      split_ifs
      · cases q <;> rfl
      · rfl

lemma advStep_buyerPoints_mono {n : ℕ} {st : AdvState n} (hst : st.WF)
    {q : PrefixQuery n} (_hq : q.Valid) (_hlt : st.stepCount < Q n) (i : Fin n) :
    st.buyerPoints i ⊆ (advStep st q).1.buyerPoints i := by
  unfold advStep
  rw [maybeSelectGroup_buyerPoints]
  unfold advQueryStep
  dsimp only
  cases hfind : findGroupIdx? st.groups q.buyer with
  | none =>
      dsimp only
      by_cases hia : i = q.buyer
      · subst hia; rw [Function.update_self]; exact Finset.subset_insert _ _
      · rw [Function.update_of_ne hia]
  | some gIdx =>
      obtain ⟨hgIdx, _⟩ :=
        (findGroupIdx?_eq_some_iff hst.groups_disjoint q.buyer gIdx).mp hfind
      simp only [hgIdx, ↓reduceDIte]
      cases q with
      | eval a x =>
          dsimp only [PrefixQuery.buyer]
          by_cases hia : i = a
          · subst hia; rw [Function.update_self]; exact Finset.subset_insert _ _
          · rw [Function.update_of_ne hia]
      | inv a target =>
          dsimp only [PrefixQuery.buyer]
          by_cases hia : i = a
          · subst hia; rw [Function.update_self]; exact Finset.subset_insert _ _
          · rw [Function.update_of_ne hia]

lemma advStep_blockGrid_eq_of_le {n : ℕ} {st : AdvState n} (hst : st.WF)
    {q : PrefixQuery n} (hq : q.Valid) (hlt : st.stepCount < Q n)
    {i : ℕ} (hi : i ≤ st.groups.length) :
    (advStep st q).1.blockGrid i = st.blockGrid i := by
  have hmid := advQueryStep_midWF hst hq hlt
  have hmid_bg : (advQueryStep st q).1.blockGrid = st.blockGrid := by
    unfold advQueryStep
    dsimp only
    cases hfind : findGroupIdx? st.groups q.buyer with
    | none => rfl
    | some gIdx =>
        obtain ⟨hgIdx, _⟩ :=
          (findGroupIdx?_eq_some_iff hst.groups_disjoint q.buyer gIdx).mp hfind
        simp only [hgIdx, ↓reduceDIte]
        cases q <;> rfl
  have hstep_mid : (advQueryStep st q).1.stepCount = st.stepCount + 1 := by
    have h1 := advStep_stepCount st q
    unfold advStep at h1
    rwa [maybeSelectGroup_stepCount] at h1
  have hmid_len : (advQueryStep st q).1.groups.length = st.groups.length := by
    rw [hmid.groups_length_prev, hstep_mid, Nat.add_sub_cancel, hst.groups_length]
  unfold advStep
  dsimp only
  unfold maybeSelectGroup
  split_ifs with hmod h5
  · unfold selectGroupNow
    dsimp only
    rw [Function.update_of_ne (by omega), hmid_bg]
  · rw [hmid_bg]
  · rw [hmid_bg]

/-! #### Lemma 2.3 (`lb:real`, p. 4): Prefix Conservation and Reply Realization -/

lemma advStep_realizeProfile_eq_mid {n : ℕ} {st : AdvState n} (hst : st.WF)
    {q : PrefixQuery n} (hq : q.Valid) (hlt : st.stepCount < Q n) :
    realizeProfile (advStep st q).1 = realizeProfile (advQueryStep st q).1 := by
  have hmid := advQueryStep_midWF hst hq hlt
  unfold advStep
  exact realizeProfile_maybeSelectGroup (advQueryStep st q).1 hmid.blockGrid_isGrid
    (fun j x hx => hmid.allGrid_isGrid.subset_cake x (hmid.buyerPoints_subset_allGrid j hx))

/-- **Lemma 2.3 (Prefix conservation on `[0, x]`, p. 4)**:
Advancing `st` by `advStep st q` preserves `(realizeProfile _ i).val [0, x]` at every earlier
query point `x ∈ st.buyerPoints i` of every buyer `i`. -/
theorem advStep_val_Icc_zero_eq {n : ℕ} {st : AdvState n} (hst : st.WF)
    {q : PrefixQuery n} (hq : q.Valid) (hlt : st.stepCount < Q n)
    (i : Fin n) {x : ℝ} (hx : x ∈ st.buyerPoints i) :
    (realizeProfile (advStep st q).1 i).val (Set.Icc 0 x) =
      (realizeProfile st i).val (Set.Icc 0 x) := by
  rw [advStep_realizeProfile_eq_mid hst hq hlt]
  unfold advQueryStep
  dsimp only
  cases hfind_q : findGroupIdx? st.groups q.buyer with
  | none =>
      dsimp only
      rfl
  | some gIdx =>
      obtain ⟨hgIdx, ha_mem⟩ :=
        (findGroupIdx?_eq_some_iff hst.groups_disjoint q.buyer gIdx).mp hfind_q
      simp only [hgIdx, ↓reduceDIte]
      have hX_card : (gridShortfalls n st.allGrid).card ≤ 2 ^ (Q n + 1) :=
        hst.card_gridShortfalls_allGrid_le
      have hhs_len : (st.transfers.map TransferRecord.amount).length ≤ Q n := by
        rw [List.length_map]; exact hst.transfers_length_le.trans hst.stepCount_le_Q
      have hgk : (st.groups[gIdx]'hgIdx).groupIdx ≤ k n := by
        rw [hst.groups_idx gIdx hgIdx]
        have hlen := hst.numSelectedGroups_le_k
        unfold AdvState.numSelectedGroups at hlen; omega
      have hwf_grp := hst.groups_wf _ (List.getElem_mem hgIdx)
      have hhelper :
          ∀ (grp' : GroupState n) (nextName' : ℕ) (optTau : Option TransferRecord) (pt : ℝ),
            GroupStepOutcome st.stepCount st.nextName st.blockGrid st.buyerPoints
              st.allGrid (st.transfers.map TransferRecord.amount)
              (st.groups[gIdx]'hgIdx) q.buyer grp' nextName' optTau pt →
            (realizeProfile
              { st with
                stepCount := st.stepCount + 1
                allGrid := insert pt st.allGrid
                buyerPoints := Function.update st.buyerPoints q.buyer
                  (insert pt (st.buyerPoints q.buyer))
                blockCounts := Function.update st.blockCounts q.buyer
                  (st.blockCounts q.buyer + 1)
                groups := st.groups.set gIdx grp'
                nextName := nextName'
                transfers := appendOptTransfer st.transfers optTau } i).val (Set.Icc 0 x) =
              (realizeProfile st i).val (Set.Icc 0 x) := by
        intro grp' nextName' optTau pt ho
        have hfind_set : findGroupIdx? (st.groups.set gIdx grp') i = findGroupIdx? st.groups i :=
          findGroupIdx?_set st.groups gIdx grp' hgIdx ho.members_finset_eq i
        cases hfind_i : findGroupIdx? st.groups i with
        | none =>
            rw [realizeProfile_of_findGroupIdx?_none (hfind_set.trans hfind_i),
                realizeProfile_of_findGroupIdx?_none hfind_i]
        | some j =>
            obtain ⟨hj, hi_mem_j⟩ :=
              (findGroupIdx?_eq_some_iff hst.groups_disjoint i j).mp hfind_i
            have hj' : j < (st.groups.set gIdx grp').length := by simp [hj]
            rw [realizeProfile_of_findGroupIdx?_some (hfind_set.trans hfind_i) hj',
                realizeProfile_of_findGroupIdx?_some hfind_i hj]
            dsimp only
            rw [List.getElem_set]
            split_ifs with heq
            · subst heq
              rw [ho.memberSign_eq i]
              have hx_grid : x ∈ (st.groups[gIdx]'hgIdx).grid :=
                hwf_grp.member_points_subset_grid i hi_mem_j hx
              exact ho.prefix_conserve ((st.groups[gIdx]'hgIdx).memberSign i)
                ((st.groups[gIdx]'hgIdx).abs_memberSign_le_one i) x hx_grid
            · rfl
      cases q with
      | eval a xq =>
          dsimp [PrefixQuery.buyer, PrefixQuery.Valid] at ha_mem hq hhelper ⊢
          obtain ⟨ho, _, _⟩ :=
            groupEvalStep_spec hst.hn hlt hX_card hhs_len hgk hwf_grp ha_mem hq
          exact hhelper _ _ _ xq ho
      | inv a target =>
          dsimp [PrefixQuery.buyer, PrefixQuery.Valid] at ha_mem hq hhelper ⊢
          obtain ⟨ho, _, _⟩ :=
            groupInvStep_spec hst.hn hlt hX_card hhs_len hgk hwf_grp ha_mem hq
          exact hhelper _ _ _ _ ho

/-- **Lemma 2.3 (Suffix conservation on `[x, 1]`, p. 4)**. -/
theorem advStep_val_Icc_one_eq {n : ℕ} {st : AdvState n} (hst : st.WF)
    {q : PrefixQuery n} (hq : q.Valid) (hlt : st.stepCount < Q n)
    (i : Fin n) {x : ℝ} (hx : x ∈ st.buyerPoints i) :
    (realizeProfile (advStep st q).1 i).val (Set.Icc x 1) =
      (realizeProfile st i).val (Set.Icc x 1) := by
  have hst' := advStep_wf hst hq hlt
  have hx_cake := hst.buyerPoints_subset_cake i x hx
  have h1 := (realizeProfile (advStep st q).1 i).val_Icc_eq_sub hx_cake.1 hx_cake.2
  have h2 := (realizeProfile st i).val_Icc_eq_sub hx_cake.1 hx_cake.2
  have hc1 : (realizeProfile (advStep st q).1 i).val (Set.Icc 0 1) = 1 :=
    realizeProfile_val_cake hst' i
  have hc2 : (realizeProfile st i).val (Set.Icc 0 1) = 1 :=
    realizeProfile_val_cake hst i
  rw [h1, h2, hc1, hc2, advStep_val_Icc_zero_eq hst hq hlt i hx]

/-- **Lemma 2.3 (Interval conservation on `[x, y]`, p. 4)**:
Advancing `st` by `advStep st q` preserves `(realizeProfile _ i).val [x, y]` between any two
earlier query points `x, y ∈ st.buyerPoints i`. -/
theorem advStep_val_Icc_eq {n : ℕ} {st : AdvState n} (hst : st.WF)
    {q : PrefixQuery n} (hq : q.Valid) (hlt : st.stepCount < Q n)
    (i : Fin n) {x y : ℝ} (hx : x ∈ st.buyerPoints i) (hy : y ∈ st.buyerPoints i) :
    (realizeProfile (advStep st q).1 i).val (Set.Icc x y) =
      (realizeProfile st i).val (Set.Icc x y) := by
  by_cases hxy : x ≤ y
  · have hx0 := (hst.buyerPoints_subset_cake i x hx).1
    rw [(realizeProfile (advStep st q).1 i).val_Icc_eq_sub hx0 hxy,
        (realizeProfile st i).val_Icc_eq_sub hx0 hxy,
        advStep_val_Icc_zero_eq hst hq hlt i hx,
        advStep_val_Icc_zero_eq hst hq hlt i hy]
  · rw [Set.Icc_eq_empty hxy, CakeValuation.val_empty, CakeValuation.val_empty]

/-- **Lemma 2.3 (Evaluation reply realization, p. 4)**:
On `q = .eval a x` (`x ∈ Cake`), `x ∈ st'.buyerPoints a` and the returned reply `r` equals
`(realizeProfile st' a).val (Set.Icc 0 x)`. -/
theorem advStep_eval_spec {n : ℕ} {st : AdvState n} (hst : st.WF)
    {a : Fin n} {x : ℝ} (hx : x ∈ Cake) (hlt : st.stepCount < Q n) :
    let res := advStep st (.eval a x)
    x ∈ res.1.buyerPoints a ∧
    res.2 = (realizeProfile res.1 a).val (Set.Icc 0 x) := by
  have hq : (PrefixQuery.eval a x).Valid := hx
  dsimp only
  have hprof := advStep_realizeProfile_eq_mid hst hq hlt
  have hbp : (advStep st (.eval a x)).1.buyerPoints =
      (advQueryStep st (.eval a x)).1.buyerPoints := by
    unfold advStep; exact maybeSelectGroup_buyerPoints _
  have hr_eq : (advStep st (.eval a x)).2 = (advQueryStep st (.eval a x)).2.1 := rfl
  rw [hbp, hr_eq, hprof]
  unfold advQueryStep
  dsimp [PrefixQuery.buyer]
  cases hfind : findGroupIdx? st.groups a with
  | none =>
      dsimp only
      refine ⟨by rw [Function.update_self]; exact Finset.mem_insert_self _ _, ?_⟩
      rw [realizeProfile_of_findGroupIdx?_none (st :=
            { st with
              stepCount := st.stepCount + 1
              allGrid := insert x st.allGrid
              buyerPoints := Function.update st.buyerPoints a (insert x (st.buyerPoints a))
              blockCounts := Function.update st.blockCounts a (st.blockCounts a + 1) }) hfind,
          uniformValuation_val_Icc_zero hx.1 hx.2]
  | some gIdx =>
      obtain ⟨hgIdx, ha_mem⟩ :=
        (findGroupIdx?_eq_some_iff hst.groups_disjoint a gIdx).mp hfind
      simp only [hgIdx, ↓reduceDIte]
      have hX_card : (gridShortfalls n st.allGrid).card ≤ 2 ^ (Q n + 1) :=
        hst.card_gridShortfalls_allGrid_le
      have hhs_len : (st.transfers.map TransferRecord.amount).length ≤ Q n := by
        rw [List.length_map]; exact hst.transfers_length_le.trans hst.stepCount_le_Q
      have hgk : (st.groups[gIdx]'hgIdx).groupIdx ≤ k n := by
        rw [hst.groups_idx gIdx hgIdx]
        have hlen := hst.numSelectedGroups_le_k
        unfold AdvState.numSelectedGroups at hlen; omega
      have hwf_grp := hst.groups_wf _ (List.getElem_mem hgIdx)
      obtain ⟨ho, hr_val, _⟩ :=
        groupEvalStep_spec hst.hn hlt hX_card hhs_len hgk hwf_grp ha_mem hx
      set ev := groupEvalStep (st.groups[gIdx]'hgIdx).groupIdx (st.stepCount + 1)
        st.nextName st.allGrid (st.transfers.map TransferRecord.amount)
        (st.groups[gIdx]'hgIdx) ((st.groups[gIdx]'hgIdx).memberSign a) x
      refine ⟨by rw [Function.update_self]; exact Finset.mem_insert_self _ _, ?_⟩
      have hfind' : findGroupIdx? (st.groups.set gIdx ev.1) a = some gIdx := by
        rw [findGroupIdx?_set st.groups gIdx ev.1 hgIdx ho.members_finset_eq a]
        exact hfind
      have hgIdx' : gIdx < (st.groups.set gIdx ev.1).length := by simp [hgIdx]
      rw [realizeProfile_of_findGroupIdx?_some hfind' hgIdx']
      dsimp only
      rw [List.getElem_set_self, ho.memberSign_eq a]
      exact hr_val

/-- **Lemma 2.3 (Inversion reply realization, p. 4)**:
On `q = .inv a target` (`target ∈ Cake`), the returned point `r` satisfies `r ∈ Cake`,
`r ∈ st'.buyerPoints a`, and `(realizeProfile st' a).val (Set.Icc 0 r) = target`. -/
theorem advStep_inv_spec {n : ℕ} {st : AdvState n} (hst : st.WF)
    {a : Fin n} {target : ℝ} (ht : target ∈ Cake) (hlt : st.stepCount < Q n) :
    let res := advStep st (.inv a target)
    res.2 ∈ Cake ∧
    res.2 ∈ res.1.buyerPoints a ∧
    (realizeProfile res.1 a).val (Set.Icc 0 res.2) = target := by
  have hq : (PrefixQuery.inv a target).Valid := ht
  dsimp only
  have hprof := advStep_realizeProfile_eq_mid hst hq hlt
  have hbp : (advStep st (.inv a target)).1.buyerPoints =
      (advQueryStep st (.inv a target)).1.buyerPoints := by
    unfold advStep; exact maybeSelectGroup_buyerPoints _
  have hr_eq : (advStep st (.inv a target)).2 = (advQueryStep st (.inv a target)).2.1 := rfl
  rw [hbp, hr_eq, hprof]
  unfold advQueryStep
  dsimp [PrefixQuery.buyer]
  cases hfind : findGroupIdx? st.groups a with
  | none =>
      dsimp only
      refine ⟨ht, by rw [Function.update_self]; exact Finset.mem_insert_self _ _, ?_⟩
      rw [realizeProfile_of_findGroupIdx?_none (st :=
            { st with
              stepCount := st.stepCount + 1
              allGrid := insert target st.allGrid
              buyerPoints := Function.update st.buyerPoints a (insert target (st.buyerPoints a))
              blockCounts := Function.update st.blockCounts a (st.blockCounts a + 1) }) hfind,
          uniformValuation_val_Icc_zero ht.1 ht.2]
  | some gIdx =>
      obtain ⟨hgIdx, ha_mem⟩ :=
        (findGroupIdx?_eq_some_iff hst.groups_disjoint a gIdx).mp hfind
      simp only [hgIdx, ↓reduceDIte]
      have hX_card : (gridShortfalls n st.allGrid).card ≤ 2 ^ (Q n + 1) :=
        hst.card_gridShortfalls_allGrid_le
      have hhs_len : (st.transfers.map TransferRecord.amount).length ≤ Q n := by
        rw [List.length_map]; exact hst.transfers_length_le.trans hst.stepCount_le_Q
      have hgk : (st.groups[gIdx]'hgIdx).groupIdx ≤ k n := by
        rw [hst.groups_idx gIdx hgIdx]
        have hlen := hst.numSelectedGroups_le_k
        unfold AdvState.numSelectedGroups at hlen; omega
      have hwf_grp := hst.groups_wf _ (List.getElem_mem hgIdx)
      obtain ⟨ho, hpt_cake, hpt_val⟩ :=
        groupInvStep_spec hst.hn hlt hX_card hhs_len hgk hwf_grp ha_mem ht
      set iv := groupInvStep (st.groups[gIdx]'hgIdx).groupIdx (st.stepCount + 1)
        st.nextName st.allGrid (st.transfers.map TransferRecord.amount)
        (st.groups[gIdx]'hgIdx) ((st.groups[gIdx]'hgIdx).memberSign a) target
      refine ⟨hpt_cake, by rw [Function.update_self]; exact Finset.mem_insert_self _ _, ?_⟩
      have hfind' : findGroupIdx? (st.groups.set gIdx iv.1) a = some gIdx := by
        rw [findGroupIdx?_set st.groups gIdx iv.1 hgIdx ho.members_finset_eq a]
        exact hfind
      have hgIdx' : gIdx < (st.groups.set gIdx iv.1).length := by simp [hgIdx]
      rw [realizeProfile_of_findGroupIdx?_some hfind' hgIdx']
      dsimp only
      rw [List.getElem_set_self, ho.memberSign_eq a]
      exact hpt_val

/-! ### 4. Robertson–Webb to Prefix-Query Simulation and Padded `Q`-Query Dichotomy -/

/-- Any valid prefix-query adversary step preserves reachability of an existing Robertson–Webb
transcript `rs` whose query points are already recorded in `st.buyerPoints`, and keeps all
query points of `rs` inside `(advStep st q).1.buyerPoints`. -/
theorem _root_.LeanCubic.IsReachableTranscript.of_advStep {n : ℕ} {P : RWProtocol n}
    {st : AdvState n} (hst : st.WF) {q : PrefixQuery n} (hq : q.Valid)
    (hlt : st.stepCount < Q n) {rs : List ℝ}
    (hrs : IsReachableTranscript P (realizeProfile st) rs)
    (hqpts : ∀ i : Fin n, rwQueryPoints P (realizeProfile st) rs i ⊆ st.buyerPoints i) :
    IsReachableTranscript P (realizeProfile (advStep st q).1) rs ∧
    (∀ i : Fin n,
      rwQueryPoints P (realizeProfile (advStep st q).1) rs i ⊆
        (advStep st q).1.buyerPoints i) := by
  refine ⟨?_, fun i => (hqpts i).trans (advStep_buyerPoints_mono hst hq hlt i)⟩
  induction hrs with
  | nil => exact .nil
  | @snoc rs₀ r _hrs₀ hl ih =>
      have hqpts₀ : ∀ i : Fin n, rwQueryPoints P (realizeProfile st) rs₀ i ⊆ st.buyerPoints i := by
        intro i
        have h := hqpts i
        rw [rwQueryPoints_snoc] at h
        exact Finset.subset_union_left.trans h
      have hstep_pts :
          ∀ i : Fin n, rwStepQueryPoints (P.step rs₀) r i ⊆ st.buyerPoints i := by
        intro i
        have h := hqpts i
        rw [rwQueryPoints_snoc] at h
        exact Finset.subset_union_right.trans h
      refine (ih hqpts₀).snoc ?_
      cases hact : P.step rs₀ with
      | done _ =>
          rw [hact] at hl
          exact False.elim hl
      | eval a u w =>
          rw [hact] at hl
          rcases hl with ⟨hu0, huw, hw1, hr_eq⟩
          have hpair : ({u, w} : Finset ℝ) ⊆ st.buyerPoints a := by
            simpa [rwStepQueryPoints, hact] using hstep_pts a
          have hu_mem : u ∈ st.buyerPoints a := hpair (by simp)
          have hw_mem : w ∈ st.buyerPoints a := hpair (by simp)
          refine ⟨hu0, huw, hw1, ?_⟩
          rw [advStep_val_Icc_eq hst hq hlt a hu_mem hw_mem]
          exact hr_eq
      | cut a u t =>
          rw [hact] at hl
          rcases hl with ⟨hu0, hu1, ht0, ht1, hur, hr1, hval⟩
          have hpair : ({u, r} : Finset ℝ) ⊆ st.buyerPoints a := by
            simpa [rwStepQueryPoints, hact] using hstep_pts a
          have hu_mem : u ∈ st.buyerPoints a := hpair (by simp)
          have hr_mem : r ∈ st.buyerPoints a := hpair (by simp)
          refine ⟨hu0, hu1, ht0, ?_, hur, hr1, ?_⟩
          · rw [advStep_val_Icc_one_eq hst hq hlt a hu_mem]
            exact ht1
          · rw [advStep_val_Icc_eq hst hq hlt a hu_mem hr_mem]
            exact hval

/-- Group-grid prefix conservation: for any member `a` of a selected group `grp ∈ st.groups`,
advancing `st` by any valid `advStep` preserves `(realizeProfile _ a).val [0, y]` at *every*
coordinate `y ∈ grp.grid` (even if `y ∉ st.buyerPoints a`). -/
lemma advStep_group_grid_val_Icc_zero_eq {n : ℕ} {st : AdvState n} (hst : st.WF)
    {q : PrefixQuery n} (hq : q.Valid) (hlt : st.stepCount < Q n)
    {grp : GroupState n} (hgrp : grp ∈ st.groups)
    {a : Fin n} (ha : a ∈ grp.members) {y : ℝ} (hy : y ∈ grp.grid) :
    (realizeProfile (advStep st q).1 a).val (Set.Icc 0 y) =
      (realizeProfile st a).val (Set.Icc 0 y) := by
  obtain ⟨aIdx, haIdx, rfl⟩ := List.mem_iff_getElem.mp hgrp
  have hfind_a : findGroupIdx? st.groups a = some aIdx :=
    (findGroupIdx?_eq_some_iff hst.groups_disjoint a aIdx).mpr ⟨haIdx, ha⟩
  rw [advStep_realizeProfile_eq_mid hst hq hlt]
  unfold advQueryStep
  dsimp only
  cases hfind_q : findGroupIdx? st.groups q.buyer with
  | none =>
      cases q <;> rfl
  | some gIdx =>
      obtain ⟨hgIdx, hq_mem⟩ :=
        (findGroupIdx?_eq_some_iff hst.groups_disjoint q.buyer gIdx).mp hfind_q
      simp only [hgIdx, ↓reduceDIte]
      have hX_card : (gridShortfalls n st.allGrid).card ≤ 2 ^ (Q n + 1) :=
        hst.card_gridShortfalls_allGrid_le
      have hhs_len : (st.transfers.map TransferRecord.amount).length ≤ Q n := by
        rw [List.length_map]; exact hst.transfers_length_le.trans hst.stepCount_le_Q
      have hgk : (st.groups[gIdx]'hgIdx).groupIdx ≤ k n := by
        rw [hst.groups_idx gIdx hgIdx]
        have hlen := hst.numSelectedGroups_le_k
        unfold AdvState.numSelectedGroups at hlen; omega
      have hwf_grp := hst.groups_wf _ (List.getElem_mem hgIdx)
      have hhelper :
          ∀ (grp' : GroupState n) (nextName' : ℕ) (optTau : Option TransferRecord) (pt : ℝ),
            GroupStepOutcome st.stepCount st.nextName st.blockGrid st.buyerPoints
              st.allGrid (st.transfers.map TransferRecord.amount)
              (st.groups[gIdx]'hgIdx) q.buyer grp' nextName' optTau pt →
            (realizeProfile
              { st with
                stepCount := st.stepCount + 1
                allGrid := insert pt st.allGrid
                buyerPoints := Function.update st.buyerPoints q.buyer
                  (insert pt (st.buyerPoints q.buyer))
                blockCounts := Function.update st.blockCounts q.buyer
                  (st.blockCounts q.buyer + 1)
                groups := st.groups.set gIdx grp'
                nextName := nextName'
                transfers := appendOptTransfer st.transfers optTau } a).val (Set.Icc 0 y) =
              (realizeProfile st a).val (Set.Icc 0 y) := by
        intro grp' nextName' optTau pt ho
        have hfind_set : findGroupIdx? (st.groups.set gIdx grp') a = some aIdx := by
          rw [findGroupIdx?_set st.groups gIdx grp' hgIdx ho.members_finset_eq a]
          exact hfind_a
        have haIdx' : aIdx < (st.groups.set gIdx grp').length := by simp [haIdx]
        rw [realizeProfile_of_findGroupIdx?_some hfind_set haIdx',
            realizeProfile_of_findGroupIdx?_some hfind_a haIdx]
        dsimp only
        rw [List.getElem_set]
        split_ifs with heq
        · subst heq
          rw [ho.memberSign_eq a]
          exact ho.prefix_conserve ((st.groups[gIdx]'hgIdx).memberSign a)
            ((st.groups[gIdx]'hgIdx).abs_memberSign_le_one a) y hy
        · rfl
      cases q with
      | eval qb xq =>
          dsimp [PrefixQuery.buyer, PrefixQuery.Valid] at hq_mem hq hhelper ⊢
          obtain ⟨ho, _, _⟩ :=
            groupEvalStep_spec hst.hn hlt hX_card hhs_len hgk hwf_grp hq_mem hq
          exact hhelper _ _ _ xq ho
      | inv qb target =>
          dsimp [PrefixQuery.buyer, PrefixQuery.Valid] at hq_mem hq hhelper ⊢
          obtain ⟨ho, _, _⟩ :=
            groupInvStep_spec hst.hn hlt hX_card hhs_len hgk hwf_grp hq_mem hq
          exact hhelper _ _ _ _ ho

/-- Group-grid suffix conservation on `[y, 1]` for every `y ∈ grp.grid`. -/
lemma advStep_group_grid_val_Icc_one_eq {n : ℕ} {st : AdvState n} (hst : st.WF)
    {q : PrefixQuery n} (hq : q.Valid) (hlt : st.stepCount < Q n)
    {grp : GroupState n} (hgrp : grp ∈ st.groups)
    {a : Fin n} (ha : a ∈ grp.members) {y : ℝ} (hy : y ∈ grp.grid) :
    (realizeProfile (advStep st q).1 a).val (Set.Icc y 1) =
      (realizeProfile st a).val (Set.Icc y 1) := by
  have hst' := advStep_wf hst hq hlt
  have hy_cake : y ∈ Cake := (hst.groups_wf grp hgrp).cells_wf.isGrid.subset_cake y hy
  have hc1 : (realizeProfile (advStep st q).1 a).val (Set.Icc 0 1) = 1 :=
    realizeProfile_val_cake hst' a
  have hc2 : (realizeProfile st a).val (Set.Icc 0 1) = 1 :=
    realizeProfile_val_cake hst a
  rw [(realizeProfile (advStep st q).1 a).val_Icc_eq_sub hy_cake.1 hy_cake.2,
      (realizeProfile st a).val_Icc_eq_sub hy_cake.1 hy_cake.2,
      hc1, hc2,
      advStep_group_grid_val_Icc_zero_eq hst hq hlt hgrp ha hy]

/-- Any buyer `a` not yet in a selected group (`findGroupIdx? st.groups a = none`) still has
`uniformValuation` immediately after `advStep st q` (even if `advStep` selects `a` into a fresh
zero-balance group at the end of a completed block). -/
lemma advStep_unselected_realizeProfile_eq {n : ℕ} {st : AdvState n} (hst : st.WF)
    {q : PrefixQuery n} (hq : q.Valid) (hlt : st.stepCount < Q n)
    {a : Fin n} (hnone : findGroupIdx? st.groups a = none) :
    realizeProfile (advStep st q).1 a = realizeProfile st a := by
  rw [advStep_realizeProfile_eq_mid hst hq hlt, realizeProfile_of_findGroupIdx?_none hnone]
  unfold advQueryStep
  dsimp only
  cases hfind_q : findGroupIdx? st.groups q.buyer with
  | none =>
      cases q <;> exact realizeProfile_of_findGroupIdx?_none hnone
  | some gIdx =>
      obtain ⟨hgIdx, hq_mem⟩ :=
        (findGroupIdx?_eq_some_iff hst.groups_disjoint q.buyer gIdx).mp hfind_q
      simp only [hgIdx, ↓reduceDIte]
      have hX_card : (gridShortfalls n st.allGrid).card ≤ 2 ^ (Q n + 1) :=
        hst.card_gridShortfalls_allGrid_le
      have hhs_len : (st.transfers.map TransferRecord.amount).length ≤ Q n := by
        rw [List.length_map]; exact hst.transfers_length_le.trans hst.stepCount_le_Q
      have hgk : (st.groups[gIdx]'hgIdx).groupIdx ≤ k n := by
        rw [hst.groups_idx gIdx hgIdx]
        have hlen := hst.numSelectedGroups_le_k
        unfold AdvState.numSelectedGroups at hlen; omega
      have hwf_grp := hst.groups_wf _ (List.getElem_mem hgIdx)
      cases q with
      | eval qb xq =>
          dsimp [PrefixQuery.buyer, PrefixQuery.Valid] at hq_mem hq ⊢
          obtain ⟨ho, _, _⟩ :=
            groupEvalStep_spec hst.hn hlt hX_card hhs_len hgk hwf_grp hq_mem hq
          apply realizeProfile_of_findGroupIdx?_none
          rw [findGroupIdx?_set st.groups gIdx _ hgIdx ho.members_finset_eq a]
          exact hnone
      | inv qb target =>
          dsimp [PrefixQuery.buyer, PrefixQuery.Valid] at hq_mem hq ⊢
          obtain ⟨ho, _, _⟩ :=
            groupInvStep_spec hst.hn hlt hX_card hhs_len hgk hwf_grp hq_mem hq
          apply realizeProfile_of_findGroupIdx?_none
          rw [findGroupIdx?_set st.groups gIdx _ hgIdx ho.members_finset_eq a]
          exact hnone

lemma CellsWF.getElem_left_mem_cellGrid {cells : List GroupCell} (hc : CellsWF cells)
    (idx : ℕ) (hidx : idx < cells.length) :
    (cells[idx]'hidx).left ∈ cellGrid cells := by
  rw [← hc.cellPtsList_get_left idx hidx, cellGrid, List.mem_toFinset]
  exact List.getElem_mem _

lemma CellsWF.getElem_right_mem_cellGrid {cells : List GroupCell} (hc : CellsWF cells)
    (idx : ℕ) (hidx : idx < cells.length) :
    (cells[idx]'hidx).right ∈ cellGrid cells := by
  rw [← hc.cellPtsList_get_right idx hidx, cellGrid, List.mem_toFinset]
  exact List.getElem_mem _

lemma CellsWF.disjoint_open_cell_cellGrid {cells : List GroupCell} (hc : CellsWF cells)
    (idx : ℕ) (hidx : idx < cells.length) :
    Disjoint (Set.Ioo (cells[idx]'hidx).left (cells[idx]'hidx).right) (cellGrid cells : Set ℝ) := by
  rw [Set.disjoint_left]
  intro z hz hzg
  rw [Finset.mem_coe, cellGrid, List.mem_toFinset] at hzg
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hzg
  rcases le_or_gt j idx with hj_le | hj_gt
  · have hle := hc.cellPtsList_mono hj_le (by rw [cellPtsList_length]; omega)
    rw [hc.cellPtsList_get_left idx hidx] at hle
    linarith [hz.1]
  · have hj_ge : idx + 1 ≤ j := hj_gt
    have hge := hc.cellPtsList_mono hj_ge hj
    rw [hc.cellPtsList_get_right idx hidx] at hge
    linarith [hz.2]

/-- Open-cell redistribution bound for Robertson–Webb cut queries: if `P.step rs = .cut a u t`
along a reachable transcript `rs` on `V`, and `u` lies strictly inside an open interval
`(cL, cR) ⊆ [0, 1]` of positive `(V a)`-measure containing no query point of `a` along `rs`,
then `t ≤ (V a).val [cR, 1]`. -/
lemma cut_target_le_of_open_interval_disjoint {n : ℕ} {P : RWProtocol n}
    (hP : IsCorrectProtocol P) {V : Fin n → CakeValuation} {rs : List ℝ}
    (hrs : IsReachableTranscript P V rs)
    {a : Fin n} {u t cL cR : ℝ}
    (hstep : P.step rs = .cut a u t)
    (hcL0 : 0 ≤ cL) (huL : cL < u) (huR : u < cR) (hcR1 : cR ≤ 1)
    (hm_pos : 0 < (V a).val (Set.Ioo cL cR))
    (hdisj : Disjoint (Set.Ioo cL cR) (rwQueryPoints P V rs a : Set ℝ)) :
    t ≤ (V a).val (Set.Icc cR 1) := by
  by_contra hlt_t
  push Not at hlt_t
  let I_cell : Set ℝ := Set.Ioo cL cR
  let I_L : Set ℝ := Set.Ioo cL u
  let I_R : Set ℝ := Set.Ioo u cR
  let m_cell : ℝ := (V a).val I_cell
  let ε : ℝ := min (m_cell / 2) ((t - (V a).val (Set.Icc cR 1)) / 2)
  have hm_pos' : 0 < m_cell := hm_pos
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_lt_m : ε < m_cell := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_lt_diff : (V a).val (Set.Icc cR 1) + ε < t := by
    have hle := min_le_right (m_cell / 2) ((t - (V a).val (Set.Icc cR 1)) / 2)
    dsimp only [ε]
    linarith
  let d_L : ℝ := (m_cell - ε) / (u - cL)
  let d_R : ℝ := ε / (cR - u)
  have hdL_nonneg : 0 ≤ d_L := div_nonneg (by linarith) (sub_pos.mpr huL).le
  have hdR_nonneg : 0 ≤ d_R := div_nonneg hε_pos.le (sub_pos.mpr huR).le
  have hIL_cake : I_L ⊆ Cake :=
    fun z hz => ⟨hcL0.trans hz.1.le, hz.2.le.trans (huR.le.trans hcR1)⟩
  have hIR_cake : I_R ⊆ Cake :=
    fun z hz => ⟨(hcL0.trans huL.le).trans hz.1.le, hz.2.le.trans hcR1⟩
  have hIL_meas : MeasurableSet I_L := measurableSet_Ioo
  have hIR_meas : MeasurableSet I_R := measurableSet_Ioo
  have hIc_meas : MeasurableSet I_cell := measurableSet_Ioo
  let μ' : Measure ℝ :=
    (V a).measure.restrict I_cellᶜ +
    ENNReal.ofReal d_L • volume.restrict I_L +
    ENNReal.ofReal d_R • volume.restrict I_R
  have hμ'_supp : μ' Cakeᶜ = 0 := by
    have h1 : ((V a).measure.restrict I_cellᶜ) Cakeᶜ = 0 := by
      rw [Measure.restrict_apply measurableSet_cake.compl]
      exact measure_mono_null Set.inter_subset_left (V a).supp
    have h2 : (volume.restrict I_L) Cakeᶜ = 0 := by
      rw [Measure.restrict_apply measurableSet_cake.compl]
      have hemp : Cakeᶜ ∩ I_L = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzc, hzL⟩ => hzc (hIL_cake hzL)
      simp [hemp]
    have h3 : (volume.restrict I_R) Cakeᶜ = 0 := by
      rw [Measure.restrict_apply measurableSet_cake.compl]
      have hemp : Cakeᶜ ∩ I_R = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzc, hzR⟩ => hzc (hIR_cake hzR)
      simp [hemp]
    simp [μ', h1, h2, h3]
  have hcake_lt_top : volume Cake < ⊤ := by
    rw [Cake, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hfin_IL : IsFiniteMeasure (volume.restrict I_L) :=
    ⟨lt_of_le_of_lt (by rw [Measure.restrict_apply_univ]; exact measure_mono hIL_cake)
      hcake_lt_top⟩
  have hfin_IR : IsFiniteMeasure (volume.restrict I_R) :=
    ⟨lt_of_le_of_lt (by rw [Measure.restrict_apply_univ]; exact measure_mono hIR_cake)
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
  have hv'_val : ∀ S : Set ℝ,
      v'.val S =
        (V a).val (S \ I_cell) + d_L * volume.real (S ∩ I_L) + d_R * volume.real (S ∩ I_R) := by
    intro S
    change μ'.real S = _
    have hfin1 : ((V a).measure.restrict I_cellᶜ) S ≠ ⊤ := measure_ne_top _ S
    have hfin2 : (ENNReal.ofReal d_L • volume.restrict I_L) S ≠ ⊤ := by
      rw [smul_apply, smul_eq_mul]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ S)).ne
    have hfin3 : (ENNReal.ofReal d_R • volume.restrict I_R) S ≠ ⊤ := by
      rw [smul_apply, smul_eq_mul]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ S)).ne
    have hfin12 :
        ((V a).measure.restrict I_cellᶜ +
          ENNReal.ofReal d_L • volume.restrict I_L) S ≠ ⊤ := by
      rw [add_apply]
      exact ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩
    have hμ'_eval :
        μ'.real S =
          ((V a).measure.restrict I_cellᶜ).real S +
          (ENNReal.ofReal d_L • volume.restrict I_L).real S +
          (ENNReal.ofReal d_R • volume.restrict I_R).real S := by
      dsimp only [μ']
      rw [measureReal_add_apply hfin12 hfin3, measureReal_add_apply hfin1 hfin2]
    rw [hμ'_eval,
        measureReal_restrict_apply' hIc_meas.compl,
        measureReal_ennreal_smul_apply, measureReal_restrict_apply' hIL_meas,
        measureReal_ennreal_smul_apply, measureReal_restrict_apply' hIR_meas,
        ENNReal.toReal_ofReal hdL_nonneg, ENNReal.toReal_ofReal hdR_nonneg]
    rfl
  have hvol_IL : volume.real I_L = u - cL := by
    simp [I_L, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr huL).le]
  have hvol_IR : volume.real I_R = cR - u := by
    simp [I_R, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr huR).le]
  have hdL_mul : d_L * volume.real I_L = m_cell - ε := by
    rw [hvol_IL]
    exact div_mul_cancel₀ (m_cell - ε) (sub_ne_zero.mpr huL.ne')
  have hdR_mul : d_R * volume.real I_R = ε := by
    rw [hvol_IR]
    exact div_mul_cancel₀ ε (sub_ne_zero.mpr huR.ne')
  have hagree : ∀ u' w' : ℝ, u' ∈ Cake → w' ∈ Cake →
      u' ∉ I_cell → w' ∉ I_cell →
      v'.val (Set.Icc u' w') = (V a).val (Set.Icc u' w') := by
    intro u' w' _ _ hu'_not hw'_not
    rw [hv'_val (Set.Icc u' w')]
    by_cases huw : u' ≤ w'
    · by_cases hw_left : w' ≤ cL
      · have hsdiff : Set.Icc u' w' \ I_cell = Set.Icc u' w' := by
          ext z; simp only [Set.mem_sdiff, Set.mem_Icc, I_cell, Set.mem_Ioo, and_iff_left_iff_imp]
          rintro ⟨_, hzw⟩ ⟨hcz, _⟩; linarith
        have hempL : Set.Icc u' w' ∩ I_L = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun z ⟨⟨_, hzw⟩, ⟨hcz, _⟩⟩ => by linarith
        have hempR : Set.Icc u' w' ∩ I_R = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun z ⟨⟨_, hzw⟩, ⟨huz, _⟩⟩ => by linarith
        simp [hsdiff, hempL, hempR]
      · by_cases hu_right : cR ≤ u'
        · have hsdiff : Set.Icc u' w' \ I_cell = Set.Icc u' w' := by
            ext z; simp only [Set.mem_sdiff, Set.mem_Icc, I_cell, Set.mem_Ioo, and_iff_left_iff_imp]
            rintro ⟨huz, _⟩ ⟨_, hzc⟩; linarith
          have hempL : Set.Icc u' w' ∩ I_L = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun z ⟨⟨huz, _⟩, ⟨_, hzu⟩⟩ => by linarith
          have hempR : Set.Icc u' w' ∩ I_R = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun z ⟨⟨huz, _⟩, ⟨_, hzc⟩⟩ => by linarith
          simp [hsdiff, hempL, hempR]
        · push Not at hw_left hu_right
          have hu_left : u' ≤ cL := by
            by_contra hgt; exact hu'_not ⟨not_le.mp hgt, hu_right⟩
          have hw_right : cR ≤ w' := by
            by_contra hlt; exact hw'_not ⟨hw_left, not_le.mp hlt⟩
          have hsub_cell : I_cell ⊆ Set.Icc u' w' :=
            fun z hz => ⟨hu_left.trans hz.1.le, hz.2.le.trans hw_right⟩
          have hsub_L : I_L ⊆ Set.Icc u' w' :=
            fun z hz => hsub_cell ⟨hz.1, lt_trans hz.2 huR⟩
          have hsub_R : I_R ⊆ Set.Icc u' w' :=
            fun z hz => hsub_cell ⟨lt_trans huL hz.1, hz.2⟩
          rw [Set.inter_eq_right.mpr hsub_L, Set.inter_eq_right.mpr hsub_R,
              hdL_mul, hdR_mul]
          have hsplit :
              (V a).val (Set.Icc u' w' \ I_cell) + (V a).val (Set.Icc u' w' ∩ I_cell) =
                (V a).val (Set.Icc u' w') :=
            measureReal_sdiff_add_inter (μ := (V a).measure) hIc_meas
          rw [Set.inter_eq_right.mpr hsub_cell] at hsplit
          change (V a).val (Set.Icc u' w' \ I_cell) + m_cell = (V a).val (Set.Icc u' w') at hsplit
          linarith
    · have hemp : Set.Icc u' w' = ∅ := Set.Icc_eq_empty huw
      simp [hemp]
  have hrs' : IsReachableTranscript P (Function.update V a v') rs :=
    hrs.of_update_disjoint hcR1 hdisj hagree
  have hvalid' : ValidAction (Function.update V a v') (P.step rs) :=
    (hP.mustSucceed_of_reachable hrs').validAction
  rw [hstep, ValidAction, Function.update_self] at hvalid'
  have ht_le_v' : t ≤ v'.val (Set.Icc u 1) := hvalid'.2.2.2
  have hsdiff_u1 : Set.Icc u 1 \ I_cell = Set.Icc cR 1 := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_Icc, I_cell, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨huz, hz1⟩, hnot⟩
      have hcLz : cL < z := lt_of_lt_of_le huL huz
      have hcRz : cR ≤ z := by
        by_contra hlt_cR
        exact hnot ⟨hcLz, not_le.mp hlt_cR⟩
      exact ⟨hcRz, hz1⟩
    · rintro ⟨hcRz, hz1⟩
      exact ⟨⟨huR.le.trans hcRz, hz1⟩, fun ⟨_, hzcR⟩ => not_lt_of_ge hcRz hzcR⟩
  have hemp_u1_L : Set.Icc u 1 ∩ I_L = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun z ⟨⟨huz, _⟩, ⟨_, hzu⟩⟩ => not_lt_of_ge huz hzu
  have hsub_u1_R : I_R ⊆ Set.Icc u 1 :=
    fun z hz => ⟨hz.1.le, hz.2.le.trans hcR1⟩
  have hv'_u1 : v'.val (Set.Icc u 1) = (V a).val (Set.Icc cR 1) + ε := by
    rw [hv'_val (Set.Icc u 1), hsdiff_u1, hemp_u1_L, Set.inter_eq_right.mpr hsub_u1_R, hdR_mul]
    simp
  linarith

/-- **Cut-query target bound**: If `rs` is a reachable Robertson–Webb transcript on
`V₀ := realizeProfile st` whose query points are recorded in `st.buyerPoints`, and
`P.step rs = .cut a u t`, then running `(st₁, v_u) := advStep st (.eval a u)` yields
`0 ≤ u ∧ u ≤ 1` and `0 ≤ v_u + t ∧ v_u + t ≤ 1`. -/
theorem advStep_cut_target_mem_cake {n : ℕ} {P : RWProtocol n} (hP : IsCorrectProtocol P)
    {st : AdvState n} (hst : st.WF) (hlt : st.stepCount < Q n)
    {rs : List ℝ} (hrs : IsReachableTranscript P (realizeProfile st) rs)
    (hqpts : ∀ i : Fin n,
      (rwQueryPoints P (realizeProfile st) rs i : Set ℝ) ⊆ (st.buyerPoints i : Set ℝ))
    {a : Fin n} {u t : ℝ} (hstep : P.step rs = .cut a u t) :
    let res₁ := advStep st (.eval a u)
    (0 ≤ u ∧ u ≤ 1) ∧ (0 ≤ res₁.2 + t ∧ res₁.2 + t ≤ 1) := by
  have hval_act : ValidAction (realizeProfile st) (P.step rs) :=
    (hP.mustSucceed_of_reachable hrs).validAction
  rw [hstep] at hval_act
  rcases hval_act with ⟨hu0, hu1, ht0, ht_le⟩
  have hu_cake : u ∈ Cake := ⟨hu0, hu1⟩
  have hq_eval : (PrefixQuery.eval a u).Valid := hu_cake
  let st₁ := (advStep st (.eval a u)).1
  let v_u := (advStep st (.eval a u)).2
  have hst₁ : st₁.WF := advStep_wf hst hq_eval hlt
  have hv_u_eq : v_u = (realizeProfile st₁ a).val (Set.Icc 0 u) :=
    (advStep_eval_spec hst hu_cake hlt).2
  have hv_u_nonneg : 0 ≤ v_u := by
    rw [hv_u_eq]; exact (realizeProfile st₁ a).val_nonneg _
  have hc1 : (realizeProfile st₁ a).val (Set.Icc 0 1) = 1 :=
    realizeProfile_val_cake hst₁ a
  have hv_u_compl : (realizeProfile st₁ a).val (Set.Icc u 1) = 1 - v_u := by
    rw [(realizeProfile st₁ a).val_Icc_eq_sub hu0 hu1, hc1, ← hv_u_eq]
  refine ⟨⟨hu0, hu1⟩, ⟨by linarith, ?_⟩⟩
  suffices ht_le₁ : t ≤ (realizeProfile st₁ a).val (Set.Icc u 1) by
    change v_u + t ≤ 1
    linarith
  cases hfind : findGroupIdx? st.groups a with
  | none =>
      have hprof_eq : realizeProfile st₁ a = realizeProfile st a :=
        advStep_unselected_realizeProfile_eq hst hq_eval hlt hfind
      rwa [hprof_eq]
  | some gIdx =>
      obtain ⟨hgIdx, ha_mem⟩ :=
        (findGroupIdx?_eq_some_iff hst.groups_disjoint a gIdx).mp hfind
      let grp := st.groups[gIdx]'hgIdx
      have hgrp_mem : grp ∈ st.groups := List.getElem_mem hgIdx
      have hwf_grp := hst.groups_wf grp hgrp_mem
      by_cases hu_grid : u ∈ grp.grid
      · rw [advStep_group_grid_val_Icc_one_eq hst hq_eval hlt hgrp_mem ha_mem hu_grid]
        exact ht_le
      · obtain ⟨idx, hidx, hxL, hxR⟩ :=
          hwf_grp.cells_wf.exists_unique_open_cell hu_cake hu_grid
        let c := grp.cells[idx]'hidx
        have hcL_grid : c.left ∈ grp.grid :=
          hwf_grp.cells_wf.getElem_left_mem_cellGrid idx hidx
        have hcR_grid : c.right ∈ grp.grid :=
          hwf_grp.cells_wf.getElem_right_mem_cellGrid idx hidx
        have hcL_cake : c.left ∈ Cake := hwf_grp.cells_wf.isGrid.subset_cake c.left hcL_grid
        have hcR_cake : c.right ∈ Cake := hwf_grp.cells_wf.isGrid.subset_cake c.right hcR_grid
        have hVa_pos : IsPosPiecewiseConst (realizeProfile st a) :=
          (realizeProfile_isNormalizedPosPiecewiseConst hst a).isPosPiecewiseConst
        have hm_pos : 0 < (realizeProfile st a).val (Set.Ioo c.left c.right) := by
          have hae : (realizeProfile st a).val (Set.Ioo c.left c.right) =
              (realizeProfile st a).val (Set.Icc c.left c.right) :=
            measureReal_congr (Ioo_ae_eq_Icc (μ := (realizeProfile st a).measure))
          rw [hae]
          exact hVa_pos.val_Icc_pos hcL_cake.1 (lt_trans hxL hxR) hcR_cake.2
        have hbp_sub_grid : (st.buyerPoints a : Set ℝ) ⊆ (grp.grid : Set ℝ) :=
          Finset.coe_subset.mpr (hwf_grp.member_points_subset_grid a ha_mem)
        have hdisj_q :
            Disjoint (Set.Ioo c.left c.right)
              (rwQueryPoints P (realizeProfile st) rs a : Set ℝ) :=
          (hwf_grp.cells_wf.disjoint_open_cell_cellGrid idx hidx).mono_right
            ((hqpts a).trans hbp_sub_grid)
        have ht_le_cR : t ≤ (realizeProfile st a).val (Set.Icc c.right 1) :=
          cut_target_le_of_open_interval_disjoint hP hrs hstep
            hcL_cake.1 hxL hxR hcR_cake.2 hm_pos hdisj_q
        have hcR_eq :
            (realizeProfile st₁ a).val (Set.Icc c.right 1) =
              (realizeProfile st a).val (Set.Icc c.right 1) :=
          advStep_group_grid_val_Icc_one_eq hst hq_eval hlt hgrp_mem ha_mem hcR_grid
        have hsub_Icc : Set.Icc c.right 1 ⊆ Set.Icc u 1 :=
          fun z hz => ⟨hxR.le.trans hz.1, hz.2⟩
        rw [← hcR_eq] at ht_le_cR
        exact ht_le_cR.trans ((realizeProfile st₁ a).val_mono hsub_Icc)

/-- Two-step prefix-query simulation of a Robertson–Webb cut query `P.step rs = .cut a u t`:
1. `(st₁, v_u) := advStep st (.eval a u)`
2. `(st₂, b) := advStep st₁ (.inv a (v_u + t))`. -/
theorem advSimCut_spec {n : ℕ} {P : RWProtocol n} (hP : IsCorrectProtocol P)
    {st : AdvState n} (hst : st.WF) (hbud : st.stepCount + 2 ≤ Q n)
    {rs : List ℝ} (hrs : IsReachableTranscript P (realizeProfile st) rs)
    (hqpts : ∀ i : Fin n, rwQueryPoints P (realizeProfile st) rs i ⊆ st.buyerPoints i)
    {a : Fin n} {u t : ℝ} (hstep : P.step rs = .cut a u t) :
    let res₁ := advStep st (.eval a u)
    let res₂ := advStep res₁.1 (.inv a (res₁.2 + t))
    res₂.1.WF ∧
    res₂.1.stepCount = st.stepCount + 2 ∧
    (0 ≤ u ∧ u ≤ 1) ∧
    (0 ≤ res₁.2 + t ∧ res₁.2 + t ≤ 1) ∧
    (u ≤ res₂.2 ∧ res₂.2 ≤ 1) ∧
    (realizeProfile res₂.1 a).val (Set.Icc u res₂.2) = t ∧
    IsReachableTranscript P (realizeProfile res₂.1) (rs ++ [res₂.2]) ∧
    (∀ i : Fin n,
      rwQueryPoints P (realizeProfile res₂.1) (rs ++ [res₂.2]) i ⊆ res₂.1.buyerPoints i) := by
  have hlt₀ : st.stepCount < Q n := by omega
  have hqpts_set :
      ∀ i : Fin n,
        (rwQueryPoints P (realizeProfile st) rs i : Set ℝ) ⊆ (st.buyerPoints i : Set ℝ) :=
    fun i => Finset.coe_subset.mpr (hqpts i)
  obtain ⟨hu_cake, htarget_cake⟩ :=
    advStep_cut_target_mem_cake hP hst hlt₀ hrs hqpts_set hstep
  have hval_act : ValidAction (realizeProfile st) (P.step rs) :=
    (hP.mustSucceed_of_reachable hrs).validAction
  rw [hstep] at hval_act
  have ht0 : 0 ≤ t := hval_act.2.2.1
  let st₁ := (advStep st (.eval a u)).1
  let v_u := (advStep st (.eval a u)).2
  have hq₁ : (PrefixQuery.eval a u).Valid := hu_cake
  have hst₁ : st₁.WF := advStep_wf hst hq₁ hlt₀
  have hsc₁ : st₁.stepCount = st.stepCount + 1 := advStep_stepCount st (.eval a u)
  have hlt₁ : st₁.stepCount < Q n := by omega
  obtain ⟨hu_mem₁, hv_u_eq⟩ := advStep_eval_spec hst hu_cake hlt₀
  obtain ⟨hrs₁, hqpts₁⟩ := hrs.of_advStep hst hq₁ hlt₀ hqpts
  let st₂ := (advStep st₁ (.inv a (v_u + t))).1
  let b := (advStep st₁ (.inv a (v_u + t))).2
  have hq₂ : (PrefixQuery.inv a (v_u + t)).Valid := htarget_cake
  have hst₂ : st₂.WF := advStep_wf hst₁ hq₂ hlt₁
  have hsc₂ : st₂.stepCount = st.stepCount + 2 := by
    change (advStep st₁ (.inv a (v_u + t))).1.stepCount = st.stepCount + 2
    rw [advStep_stepCount, hsc₁]
  obtain ⟨hb_cake, hb_mem₂, hb_val₂⟩ := advStep_inv_spec hst₁ htarget_cake hlt₁
  obtain ⟨hrs₂, hqpts₂⟩ := hrs₁.of_advStep hst₁ hq₂ hlt₁ hqpts₁
  have hu_mem₂ : u ∈ st₂.buyerPoints a :=
    advStep_buyerPoints_mono hst₁ hq₂ hlt₁ a hu_mem₁
  have hu_val₂ : (realizeProfile st₂ a).val (Set.Icc 0 u) = v_u := by
    rw [advStep_val_Icc_zero_eq hst₁ hq₂ hlt₁ a hu_mem₁, ← hv_u_eq]
  have hub : u ≤ b := by
    by_contra hgt
    push Not at hgt
    have hpos_st₂ : IsPosPiecewiseConst (realizeProfile st₂ a) :=
      (realizeProfile_isNormalizedPosPiecewiseConst hst₂ a).isPosPiecewiseConst
    have hlt_val := hpos_st₂.strictMonoOn_val_Icc_zero hb_cake hu_cake hgt
    dsimp only at hlt_val
    change (realizeProfile st₂ a).val (Set.Icc 0 b) <
      (realizeProfile st₂ a).val (Set.Icc 0 u) at hlt_val
    change (realizeProfile st₂ a).val (Set.Icc 0 b) = v_u + t at hb_val₂
    linarith
  have hub_val : (realizeProfile st₂ a).val (Set.Icc u b) = t := by
    rw [(realizeProfile st₂ a).val_Icc_eq_sub hu_cake.1 hub, hu_val₂, hb_val₂]
    ring
  have hc₂ : (realizeProfile st₂ a).val (Set.Icc 0 1) = 1 :=
    realizeProfile_val_cake hst₂ a
  have hu1_val₂ : t ≤ (realizeProfile st₂ a).val (Set.Icc u 1) := by
    rw [(realizeProfile st₂ a).val_Icc_eq_sub hu_cake.1 hu_cake.2, hc₂, hu_val₂]
    linarith [htarget_cake.2]
  have hlegal : LegalReply (realizeProfile st₂) (P.step rs) b := by
    rw [hstep]
    exact ⟨hu_cake.1, hu_cake.2, ht0, hu1_val₂, hub, hb_cake.2, hub_val⟩
  have hrs_next : IsReachableTranscript P (realizeProfile st₂) (rs ++ [b]) :=
    hrs₂.snoc hlegal
  have hqpts_next :
      ∀ i : Fin n, rwQueryPoints P (realizeProfile st₂) (rs ++ [b]) i ⊆ st₂.buyerPoints i := by
    intro i
    rw [rwQueryPoints_snoc, hstep]
    refine Finset.union_subset (hqpts₂ i) ?_
    simp only [rwStepQueryPoints]
    split_ifs with hia
    · subst hia
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hu_mem₂
      · exact hb_mem₂
    · exact Finset.empty_subset _
  exact ⟨hst₂, hsc₂, hu_cake, htarget_cake, ⟨hub, hb_cake.2⟩, hub_val, hrs_next, hqpts_next⟩

/-- Two-step prefix-query simulation of a Robertson–Webb evaluation query `P.step rs = .eval a u w`:
1. `(st₁, v_u) := advStep st (.eval a u)`
2. `(st₂, v_w) := advStep st₁ (.eval a w)`, returning `v_w - v_u`. -/
theorem advSimEval_spec {n : ℕ} {P : RWProtocol n} (hP : IsCorrectProtocol P)
    {st : AdvState n} (hst : st.WF) (hbud : st.stepCount + 2 ≤ Q n)
    {rs : List ℝ} (hrs : IsReachableTranscript P (realizeProfile st) rs)
    (hqpts : ∀ i : Fin n, rwQueryPoints P (realizeProfile st) rs i ⊆ st.buyerPoints i)
    {a : Fin n} {u w : ℝ} (hstep : P.step rs = .eval a u w) :
    let res₁ := advStep st (.eval a u)
    let res₂ := advStep res₁.1 (.eval a w)
    res₂.1.WF ∧
    res₂.1.stepCount = st.stepCount + 2 ∧
    (0 ≤ u ∧ u ≤ w ∧ w ≤ 1) ∧
    (realizeProfile res₂.1 a).val (Set.Icc u w) = res₂.2 - res₁.2 ∧
    IsReachableTranscript P (realizeProfile res₂.1) (rs ++ [res₂.2 - res₁.2]) ∧
    (∀ i : Fin n,
      rwQueryPoints P (realizeProfile res₂.1) (rs ++ [res₂.2 - res₁.2]) i ⊆
        res₂.1.buyerPoints i) := by
  have hval_act : ValidAction (realizeProfile st) (P.step rs) :=
    (hP.mustSucceed_of_reachable hrs).validAction
  rw [hstep] at hval_act
  rcases hval_act with ⟨hu0, huw, hw1⟩
  have hu_cake : u ∈ Cake := ⟨hu0, huw.trans hw1⟩
  have hw_cake : w ∈ Cake := ⟨hu0.trans huw, hw1⟩
  have hlt₀ : st.stepCount < Q n := by omega
  let st₁ := (advStep st (.eval a u)).1
  let v_u := (advStep st (.eval a u)).2
  have hq₁ : (PrefixQuery.eval a u).Valid := hu_cake
  have hst₁ : st₁.WF := advStep_wf hst hq₁ hlt₀
  have hsc₁ : st₁.stepCount = st.stepCount + 1 := advStep_stepCount st (.eval a u)
  have hlt₁ : st₁.stepCount < Q n := by omega
  obtain ⟨hu_mem₁, hv_u_eq⟩ := advStep_eval_spec hst hu_cake hlt₀
  obtain ⟨hrs₁, hqpts₁⟩ := hrs.of_advStep hst hq₁ hlt₀ hqpts
  let st₂ := (advStep st₁ (.eval a w)).1
  let v_w := (advStep st₁ (.eval a w)).2
  have hq₂ : (PrefixQuery.eval a w).Valid := hw_cake
  have hst₂ : st₂.WF := advStep_wf hst₁ hq₂ hlt₁
  have hsc₂ : st₂.stepCount = st.stepCount + 2 := by
    change (advStep st₁ (.eval a w)).1.stepCount = st.stepCount + 2
    rw [advStep_stepCount, hsc₁]
  obtain ⟨hw_mem₂, hv_w_eq⟩ := advStep_eval_spec hst₁ hw_cake hlt₁
  obtain ⟨hrs₂, hqpts₂⟩ := hrs₁.of_advStep hst₁ hq₂ hlt₁ hqpts₁
  have hu_mem₂ : u ∈ st₂.buyerPoints a :=
    advStep_buyerPoints_mono hst₁ hq₂ hlt₁ a hu_mem₁
  have hu_val₂ : (realizeProfile st₂ a).val (Set.Icc 0 u) = v_u := by
    rw [advStep_val_Icc_zero_eq hst₁ hq₂ hlt₁ a hu_mem₁, ← hv_u_eq]
  have huw_val : (realizeProfile st₂ a).val (Set.Icc u w) = v_w - v_u := by
    rw [(realizeProfile st₂ a).val_Icc_eq_sub hu0 huw, hu_val₂, ← hv_w_eq]
  have hlegal : LegalReply (realizeProfile st₂) (P.step rs) (v_w - v_u) := by
    rw [hstep]
    exact ⟨hu0, huw, hw1, huw_val.symm⟩
  have hrs_next : IsReachableTranscript P (realizeProfile st₂) (rs ++ [v_w - v_u]) :=
    hrs₂.snoc hlegal
  have hqpts_next :
      ∀ i : Fin n,
        rwQueryPoints P (realizeProfile st₂) (rs ++ [v_w - v_u]) i ⊆ st₂.buyerPoints i := by
    intro i
    rw [rwQueryPoints_snoc, hstep]
    refine Finset.union_subset (hqpts₂ i) ?_
    simp only [rwStepQueryPoints]
    split_ifs with hia
    · subst hia
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hu_mem₂
      · exact hw_mem₂
    · exact Finset.empty_subset _
  exact ⟨hst₂, hsc₂, ⟨hu0, huw, hw1⟩, huw_val, hrs_next, hqpts_next⟩

/-- Single dummy evaluation query `.eval ⟨0, _⟩ 0` used to pad an adversary run after `P` halts. -/
def advPadOne {n : ℕ} (hn : 10 ≤ n) (st : AdvState n) : AdvState n :=
  (advStep st (.eval ⟨0, by omega⟩ 0)).1

lemma advPadOne_spec {n : ℕ} {P : RWProtocol n} {st : AdvState n} (hst : st.WF)
    (hlt : st.stepCount < Q n) {rs : List ℝ}
    (hrs : IsReachableTranscript P (realizeProfile st) rs)
    (hqpts : ∀ i : Fin n, rwQueryPoints P (realizeProfile st) rs i ⊆ st.buyerPoints i) :
    (advPadOne hst.hn st).WF ∧
    (advPadOne hst.hn st).stepCount = st.stepCount + 1 ∧
    IsReachableTranscript P (realizeProfile (advPadOne hst.hn st)) rs ∧
    (∀ i : Fin n,
      rwQueryPoints P (realizeProfile (advPadOne hst.hn st)) rs i ⊆
        (advPadOne hst.hn st).buyerPoints i) := by
  have h10 := hst.hn
  have hq : (PrefixQuery.eval (⟨0, by omega⟩ : Fin n) 0).Valid := zero_mem_cake
  obtain ⟨hrs', hqpts'⟩ := hrs.of_advStep hst hq hlt hqpts
  exact ⟨advStep_wf hst hq hlt, advStep_stepCount st _, hrs', hqpts'⟩

/-- Pad `st` with `m` dummy prefix queries `.eval ⟨0, _⟩ 0` so `stepCount` reaches `Q n`. -/
def advPadSteps {n : ℕ} (hn : 10 ≤ n) : ℕ → AdvState n → AdvState n
  | 0, st => st
  | m + 1, st => advPadSteps hn m (advPadOne hn st)

lemma advPadSteps_spec {n : ℕ} {P : RWProtocol n} (hn : 10 ≤ n) :
    ∀ (m : ℕ) {st : AdvState n} (_hst : st.WF) (_hbud : st.stepCount + m ≤ Q n)
      {rs : List ℝ} (_hrs : IsReachableTranscript P (realizeProfile st) rs)
      (_hqpts : ∀ i : Fin n, rwQueryPoints P (realizeProfile st) rs i ⊆ st.buyerPoints i),
      (advPadSteps hn m st).WF ∧
      (advPadSteps hn m st).stepCount = st.stepCount + m ∧
      IsReachableTranscript P (realizeProfile (advPadSteps hn m st)) rs ∧
      (∀ i : Fin n,
        rwQueryPoints P (realizeProfile (advPadSteps hn m st)) rs i ⊆
          (advPadSteps hn m st).buyerPoints i)
  | 0, _, hst, _, _, hrs, hqpts => ⟨hst, Nat.add_zero _, hrs, hqpts⟩
  | m + 1, st, hst, hbud, _, hrs, hqpts => by
      have hlt : st.stepCount < Q n := by omega
      obtain ⟨hst₁, hsc₁, hrs₁, hqpts₁⟩ := advPadOne_spec hst hlt hrs hqpts
      have hbud₁ : (advPadOne hn st).stepCount + m ≤ Q n := by
        rw [hsc₁]; omega
      obtain ⟨hstF, hscF, hrsF, hqptsF⟩ :=
        advPadSteps_spec hn m hst₁ hbud₁ hrs₁ hqpts₁
      refine ⟨hstF, ?_, hrsF, hqptsF⟩
      dsimp only [advPadSteps]
      rw [hscF, hsc₁]
      omega

/-- One Robertson–Webb simulation step against the prefix-query adversary (pausing once `.done`). -/
def rwAdvSimStep {n : ℕ} (P : RWProtocol n) (st : AdvState n) (rs : List ℝ) :
    AdvState n × List ℝ :=
  match P.step rs with
  | .done _ => (st, rs)
  | .eval a u w =>
      let (st₁, v_u) := advStep st (.eval a u)
      let (st₂, v_w) := advStep st₁ (.eval a w)
      (st₂, rs ++ [v_w - v_u])
  | .cut a u t =>
      let (st₁, v_u) := advStep st (.eval a u)
      let (st₂, b) := advStep st₁ (.inv a (v_u + t))
      (st₂, rs ++ [b])

/-- Iterate `rwAdvSimStep P` for `t` Robertson–Webb steps. -/
def rwAdvSimLoop {n : ℕ} (P : RWProtocol n) : ℕ → AdvState n → List ℝ → AdvState n × List ℝ
  | 0, st, rs => (st, rs)
  | t + 1, st, rs =>
      let prev := rwAdvSimLoop P t st rs
      rwAdvSimStep P prev.1 prev.2

private lemma rwAdvSimStep_spec {n : ℕ} {P : RWProtocol n} (hP : IsCorrectProtocol P)
    {t : ℕ} {st : AdvState n} {rs : List ℝ}
    (hbud : 2 * (t + 1) ≤ Q n)
    (hst : st.WF) (hsc_le : st.stepCount ≤ 2 * t) (hlen_le : rs.length ≤ t)
    (hrs : IsReachableTranscript P (realizeProfile st) rs)
    (hqpts : ∀ i : Fin n, rwQueryPoints P (realizeProfile st) rs i ⊆ st.buyerPoints i)
    (hdich : (∃ alloc, P.step rs = .done alloc) ∨ (rs.length = t ∧ st.stepCount = 2 * t)) :
    let next := rwAdvSimStep P st rs
    next.1.WF ∧
    next.1.stepCount ≤ 2 * (t + 1) ∧
    next.2.length ≤ t + 1 ∧
    IsReachableTranscript P (realizeProfile next.1) next.2 ∧
    (∀ i : Fin n, rwQueryPoints P (realizeProfile next.1) next.2 i ⊆ next.1.buyerPoints i) ∧
    ((∃ alloc, P.step next.2 = .done alloc) ∨
     (next.2.length = t + 1 ∧ next.1.stepCount = 2 * (t + 1))) := by
  dsimp only
  unfold rwAdvSimStep
  cases hstep : P.step rs with
  | done alloc =>
      dsimp only
      exact ⟨hst, by omega, by omega, hrs, hqpts, Or.inl ⟨alloc, hstep⟩⟩
  | eval a u w =>
      dsimp only
      have hnot_done : ¬ ∃ alloc, P.step rs = .done alloc := by
        rintro ⟨alloc, h⟩; rw [hstep] at h; cases h
      rcases hdich with hdone | ⟨hlen_eq, hsc_eq⟩
      · exact absurd hdone hnot_done
      · have hbud₂ : st.stepCount + 2 ≤ Q n := by omega
        obtain ⟨hst₂, hsc₂, _, _, hrs₂, hqpts₂⟩ :=
          advSimEval_spec hP hst hbud₂ hrs hqpts hstep
        refine ⟨hst₂, by omega, ?_, hrs₂, hqpts₂, Or.inr ⟨?_, by omega⟩⟩
        · rw [List.length_append, List.length_singleton]; omega
        · rw [List.length_append, List.length_singleton, hlen_eq]
  | cut a u t_cut =>
      dsimp only
      have hnot_done : ¬ ∃ alloc, P.step rs = .done alloc := by
        rintro ⟨alloc, h⟩; rw [hstep] at h; cases h
      rcases hdich with hdone | ⟨hlen_eq, hsc_eq⟩
      · exact absurd hdone hnot_done
      · have hbud₂ : st.stepCount + 2 ≤ Q n := by omega
        obtain ⟨hst₂, hsc₂, _, _, _, _, hrs₂, hqpts₂⟩ :=
          advSimCut_spec hP hst hbud₂ hrs hqpts hstep
        refine ⟨hst₂, by omega, ?_, hrs₂, hqpts₂, Or.inr ⟨?_, by omega⟩⟩
        · rw [List.length_append, List.length_singleton]; omega
        · rw [List.length_append, List.length_singleton, hlen_eq]

lemma rwAdvSimLoop_spec {n : ℕ} {P : RWProtocol n} (hP : IsCorrectProtocol P) (hn : 10 ≤ n) :
    ∀ (t : ℕ), 2 * t ≤ Q n →
      let res := rwAdvSimLoop P t (initAdvState n) []
      res.1.WF ∧
      res.1.stepCount ≤ 2 * t ∧
      res.2.length ≤ t ∧
      IsReachableTranscript P (realizeProfile res.1) res.2 ∧
      (∀ i : Fin n, rwQueryPoints P (realizeProfile res.1) res.2 i ⊆ res.1.buyerPoints i) ∧
      ((∃ alloc, P.step res.2 = .done alloc) ∨
       (res.2.length = t ∧ res.1.stepCount = 2 * t)) := by
  intro t
  induction t with
  | zero =>
      intro _
      refine ⟨initAdvState_wf hn, le_rfl, le_rfl, .nil, ?_, Or.inr ⟨rfl, rfl⟩⟩
      intro i
      dsimp only [rwAdvSimLoop]
      rw [rwQueryPoints_nil]
      exact Finset.empty_subset _
  | succ t ih =>
      intro hbud
      obtain ⟨hst, hsc_le, hlen_le, hrs, hqpts, hdich⟩ := ih (by omega)
      exact rwAdvSimStep_spec hP hbud hst hsc_le hlen_le hrs hqpts hdich

/-- **Section 2.2 Full Padded `Q`-Query Adversary Dichotomy**:
For every `n ≥ 10` and every correct deterministic Robertson–Webb protocol `P : RWProtocol n`,
EITHER:
1. (**Slow branch**): `P` does not finish within `(Q n) / 2` Robertson–Webb queries, so there exist
   a valuation profile `V`, a reachable halting transcript `rs`, and a complete envy-free allocation
   `alloc` with `(((n / 10 : ℕ) : ℝ) ^ 3) / 2 < (rs.length : ℝ)`, OR
2. (**Halting branch**): `P` halts within `(Q n) / 2` Robertson–Webb queries, and padding to
   `stF.stepCount = Q n` yields a well-formed final adversary state `stF` with `k n` selected
   5-buyer groups, `|U| = n - 4 k ≥ 6 k` uniform buyers, zero transfers in group `k n`, and a
   reachable halting complete envy-free transcript `rs` on `V := realizeProfile stF` whose
   Robertson–Webb query points for every member of every group `g` lie on `g`'s final shared grid. -/
theorem protocol_padded_run_dichotomy {n : ℕ} (hn : 10 ≤ n) {P : RWProtocol n}
    (hP : IsCorrectProtocol P) :
    (∃ (V : Fin n → CakeValuation) (rs : List ℝ) (alloc : Fin n → Set ℝ),
      IsReachableTranscript P V rs ∧
      P.step rs = .done alloc ∧
      IsCompleteEnvyFree V alloc ∧
      (((n / 10 : ℕ) : ℝ) ^ 3) / 2 < (rs.length : ℝ)) ∨
    (∃ (stF : AdvState n) (rs : List ℝ) (A : Fin n → Set ℝ),
      stF.WF ∧
      stF.stepCount = Q n ∧
      rs.length ≤ (Q n) / 2 ∧
      stF.groups.length = k n ∧
      stF.unselected.card = n - 5 * k n ∧
      stF.uniformBuyers.card = n - 4 * k n ∧
      6 * k n ≤ stF.uniformBuyers.card ∧
      (∀ u ∈ stF.uniformBuyers, realizeProfile stF u = uniformValuation) ∧
      (∀ τ ∈ stF.transfers, 1 ≤ τ.group ∧ τ.group < k n) ∧
      (∀ grp ∈ stF.groups, grp.groupIdx = k n → grp.transfers = []) ∧
      IsReachableTranscript P (realizeProfile stF) rs ∧
      P.step rs = .done A ∧
      IsCompleteEnvyFree (realizeProfile stF) A ∧
      (∀ i : Fin n, rwQueryPoints P (realizeProfile stF) rs i ⊆ stF.buyerPoints i) ∧
      (∀ grp ∈ stF.groups, ∀ m ∈ grp.members,
        rwQueryPoints P (realizeProfile stF) rs m ⊆ grp.grid)) := by
  have hQ_half : 2 * ((Q n) / 2) ≤ Q n := Nat.mul_div_le (Q n) 2
  obtain ⟨hst, hsc_le, hlen_le, hrs, hqpts, hdich⟩ :=
    rwAdvSimLoop_spec hP hn ((Q n) / 2) hQ_half
  set res := rwAdvSimLoop P ((Q n) / 2) (initAdvState n) []
  by_cases hdone_ex : ∃ A : Fin n → Set ℝ, P.step res.2 = .done A
  · right
    obtain ⟨A, hdone⟩ := hdone_ex
    let m := Q n - res.1.stepCount
    have hbud_pad : res.1.stepCount + m ≤ Q n := by
      have : res.1.stepCount ≤ Q n := hsc_le.trans hQ_half
      dsimp only [m]; omega
    have hsum_pad : res.1.stepCount + m = Q n := by
      have : res.1.stepCount ≤ Q n := hsc_le.trans hQ_half
      dsimp only [m]; omega
    obtain ⟨hstF, hscF_raw, hrsF, hqptsF⟩ :=
      advPadSteps_spec (P := P) hn m hst hbud_pad hrs hqpts
    let stF := advPadSteps hn m res.1
    have hscF : stF.stepCount = Q n := hscF_raw.trans hsum_pad
    have hgroups_len : stF.groups.length = k n := by
      rw [hstF.groups_length, hscF, Q_eq_k_mul_k_sq,
          Nat.mul_div_cancel _ (Nat.pow_pos (k_pos hn))]
    have hunsel_card : stF.unselected.card = n - 5 * k n := by
      rw [hstF.unselected_card, hgroups_len]
    have hunif_card : stF.uniformBuyers.card = n - 4 * k n := by
      rw [hstF.uniformBuyers_card, hgroups_len]
    have h6k : 6 * k n ≤ stF.uniformBuyers.card := hstF.six_mul_k_le_uniformBuyers_card
    have hcef : IsCompleteEnvyFree (realizeProfile stF) A :=
      (hP.mustSucceed_of_reachable hrsF).completeEnvyFree_of_done hdone
    have htr_bounds : ∀ τ ∈ stF.transfers, 1 ≤ τ.group ∧ τ.group < k n :=
      fun _ hτ => hstF.transfer_group_lt_k hτ
    have hlast_empty : ∀ grp ∈ stF.groups, grp.groupIdx = k n → grp.transfers = [] := by
      intro grp hgrp hgk
      rw [hstF.group_transfers_eq_filter grp hgrp, List.filter_eq_nil_iff]
      intro τ hτ
      have hlt_k : τ.group < k n := (hstF.transfer_group_lt_k hτ).2
      simp only [decide_eq_true_eq]
      omega
    have hmem_grid :
        ∀ grp ∈ stF.groups, ∀ m ∈ grp.members,
          rwQueryPoints P (realizeProfile stF) res.2 m ⊆ grp.grid := by
      intro grp hgrp mb hmb
      exact (hqptsF mb).trans ((hstF.groups_wf grp hgrp).member_points_subset_grid mb hmb)
    exact ⟨stF, res.2, A, hstF, hscF, hlen_le, hgroups_len, hunsel_card, hunif_card, h6k,
      fun u hu => realizeProfile_uniformBuyers hstF hu,
      htr_bounds, hlast_empty, hrsF, hdone, hcef, hqptsF, hmem_grid⟩
  · left
    rcases hdich with hdone | ⟨hlen_eq, _⟩
    · exact absurd hdone hdone_ex
    · have hm_suc : MustSucceed P (realizeProfile res.1) res.2 :=
        hP.mustSucceed_of_reachable hrs
      obtain ⟨rs', alloc, hpref, hrs', hdone', hcef'⟩ :=
        hm_suc.exists_halting_extension hrs
      have hne_rs : res.2 ≠ rs' := by
        intro heq
        rw [← heq] at hdone'
        exact hdone_ex ⟨alloc, hdone'⟩
      have hlt_len : res.2.length < rs'.length := by
        obtain ⟨tail, rfl⟩ := hpref
        cases tail with
        | nil =>
            simp at hne_rs
        | cons _ _ =>
            rw [List.length_append]
            simp
      have hge_succ : (Q n) / 2 + 1 ≤ rs'.length := by omega
      have hQ_lt_two : Q n < 2 * rs'.length := by
        have hrem : (Q n) % 2 < 2 := Nat.mod_lt (Q n) (by decide)
        have hdiv : 2 * ((Q n) / 2) + (Q n) % 2 = Q n := Nat.div_add_mod (Q n) 2
        omega
      have hQ_cast : ((Q n : ℕ) : ℝ) < 2 * (rs'.length : ℝ) := by
        exact_mod_cast hQ_lt_two
      have hQ_pow : ((Q n : ℕ) : ℝ) = ((n / 10 : ℕ) : ℝ) ^ 3 := by
        unfold Q k
        push_cast
        rfl
      refine ⟨realizeProfile res.1, rs', alloc, hrs', hdone', hcef', ?_⟩
      rw [← hQ_pow]
      linarith

/-- **Section 2.3 Piece-Boundary Corollary (`lb:ties` + Group Shared Grids, p. 4, lines 163–166)**:
In any final halting execution on `V := realizeProfile stF` where every buyer's Robertson–Webb
query points are recorded in `stF.buyerPoints`, for every selected group `grp ∈ stF.groups`:
* All boundaries of `A grp.p1` and `A grp.p2` lie in `grp.grid` (via twin pair `p1 ≠ p2`).
* All boundaries of `A grp.m1` and `A grp.m2` lie in `grp.grid` (via twin pair `m1 ≠ m2`).
* All boundaries of `A u` for *every* uniform buyer `u ∈ stF.uniformBuyers` lie in `grp.grid`
  (via observer `grp.obs ∈ stF.uniformBuyers` tying with all `u ∈ U`). -/
theorem final_group_piece_boundaries_mem_grid {n : ℕ} {P : RWProtocol n}
    (hP : IsCorrectProtocol P) {stF : AdvState n} (hstF : stF.WF)
    {rs : List ℝ} {A : Fin n → Set ℝ}
    (hrs : IsReachableTranscript P (realizeProfile stF) rs)
    (hdone : P.step rs = .done A)
    (hqpts : ∀ i : Fin n, rwQueryPoints P (realizeProfile stF) rs i ⊆ stF.buyerPoints i)
    {grp : GroupState n} (hgrp : grp ∈ stF.groups) :
    (∀ x : ℝ, IsPieceBoundary (A grp.p1) x ∨ IsPieceBoundary (A grp.p2) x → x ∈ grp.grid) ∧
    (∀ x : ℝ, IsPieceBoundary (A grp.m1) x ∨ IsPieceBoundary (A grp.m2) x → x ∈ grp.grid) ∧
    (∀ u ∈ stF.uniformBuyers, ∀ x : ℝ, IsPieceBoundary (A u) x → x ∈ grp.grid) := by
  have hwf_grp := hstF.groups_wf grp hgrp
  have hmem_grid :
      ∀ mb ∈ grp.members, rwQueryPoints P (realizeProfile stF) rs mb ⊆ grp.grid :=
    fun mb hmb => (hqpts mb).trans (hwf_grp.member_points_subset_grid mb hmb)
  refine ⟨?_, ?_, ?_⟩
  · intro x hbound
    have hp1_mem : grp.p1 ∈ grp.members := by simp [GroupState.members, GroupState.memberList]
    have hVp1 : IsPosPiecewiseConst (realizeProfile stF grp.p1) :=
      (realizeProfile_isNormalizedPosPiecewiseConst hstF grp.p1).isPosPiecewiseConst
    exact hmem_grid grp.p1 hp1_mem
      (twin_boundary_mem_rwQueryPoints hP hrs hdone hwf_grp.p1_ne_p2
        (realizeProfile_p1_eq_p2 hstF hgrp) hVp1 hbound)
  · intro x hbound
    have hm1_mem : grp.m1 ∈ grp.members := by simp [GroupState.members, GroupState.memberList]
    have hVm1 : IsPosPiecewiseConst (realizeProfile stF grp.m1) :=
      (realizeProfile_isNormalizedPosPiecewiseConst hstF grp.m1).isPosPiecewiseConst
    exact hmem_grid grp.m1 hm1_mem
      (twin_boundary_mem_rwQueryPoints hP hrs hdone hwf_grp.m1_ne_m2
        (realizeProfile_m1_eq_m2 hstF hgrp) hVm1 hbound)
  · intro u hu x hbound
    have hobs_mem : grp.obs ∈ grp.members := by simp [GroupState.members, GroupState.memberList]
    exact hmem_grid grp.obs hobs_mem
      (observer_uniform_boundary_mem_rwQueryPoints hP hrs hdone
        (hstF.obs_mem_uniformBuyers hgrp) hu hstF.two_le_uniformBuyers_card
        (fun i hi => realizeProfile_uniformBuyers hstF hi) hbound)

end

end LeanCubic.LowerBound

