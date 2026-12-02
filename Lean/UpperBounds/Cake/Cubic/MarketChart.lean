import Cake.Cubic.MarketRun
import Cake.NearCubic.ChartGeometry
import Cake.NearCubic.PhysicalMedian

/-! One numerical market refinement is implemented on recorded physical
intervals by at most one Cut and one Eval per active row. -/

namespace Cake.Cubic.Market
open Cake.NearCubic Cake.NearCubic.Physical
open scoped BigOperators

noncomputable section

variable {k : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- Input to a market at fixed active population. Each logical cell is an
ordered list of prepriced ordinary intervals. -/
structure ChartTable (k : ℕ) (P : Type*) [Fintype P] where
  cells : P → List (Cell k)
  row_pos : ∀ i, 0 < ∑ p, total i (cells p)
  cell_nonneg : ∀ i p, 0 ≤ total i (cells p)

namespace ChartTable

variable (M : ChartTable k P)

def rowTotal (i : Fin k) : ℝ := ∑ p, total i (M.cells p)

def numeric : Table (Fin k) P where
  raw i p := total i (M.cells p) / M.rowTotal i
  raw_nonneg i p := div_nonneg (M.cell_nonneg i p) (M.row_pos i).le
  raw_total i := by
    rw [← Finset.sum_div]
    change M.rowTotal i / M.rowTotal i = 1
    exact div_self (M.row_pos i).ne'

def halves (p : P) (owner : Fin k) : Dialogue (Fin k) (List (Cell k) × List (Cell k)) :=
  Physical.split owner (total owner (M.cells p) / 2) (M.cells p)

omit [DecidableEq P] in
theorem halves_checked (v : Fin k → Valuation) (p : P) (owner : Fin k)
    (ledger : Sound v (M.cells p)) :
    Dialogue.Checked v (spec v owner (total owner (M.cells p) / 2) (M.cells p))
      (k + 1) (M.halves p owner) := by
  have hm := M.cell_nonneg owner p
  exact split_checked v owner _ _ ledger (by linarith) (by linarith)

def leftRaw (out : List (Cell k) × List (Cell k)) (i : Fin k) : ℝ :=
  total i out.1 / M.rowTotal i

omit [DecidableEq P] in
theorem leftRaw_nonneg {v : Fin k → Valuation} {p : P} {owner : Fin k} {out}
    (actual : spec v owner (total owner (M.cells p) / 2) (M.cells p) out) (i : Fin k) :
    0 ≤ M.leftRaw out i :=
  div_nonneg (total_nonneg v out.1 actual.1 i) (M.row_pos i).le

omit [DecidableEq P] in
theorem leftRaw_le {v : Fin k → Valuation} {p : P} {owner : Fin k} {out}
    (actual : spec v owner (total owner (M.cells p) / 2) (M.cells p) out) (i : Fin k) :
    M.leftRaw out i ≤ M.numeric.raw i p := by
  exact div_le_div_of_nonneg_right
    (by linarith only [actual.2.2.2.2 i, total_nonneg v out.2 actual.2.1 i])
    (M.row_pos i).le

omit [DecidableEq P] in
theorem leftRaw_owner {v : Fin k → Valuation} {p : P} {owner : Fin k} {out}
    (actual : spec v owner (total owner (M.cells p) / 2) (M.cells p) out) :
    M.leftRaw out owner = M.numeric.raw owner p / 2 := by
  change total owner out.1 / M.rowTotal owner = _
  rw [actual.2.2.2.1]
  show total owner (M.cells p) / 2 / M.rowTotal owner =
    total owner (M.cells p) / M.rowTotal owner / 2
  ring

def refinedCells (p : P) (out : List (Cell k) × List (Cell k)) :
    Option P → List (Cell k)
  | none => out.1
  | some q => if q = p then out.2 else M.cells q

theorem refined_rowTotal_of_conservation {p : P} {out}
    (conserves : ∀ i, total i out.1 + total i out.2 = total i (M.cells p)) (i : Fin k) :
    (∑ q, total i (M.refinedCells p out q)) = M.rowTotal i := by
  rw [Fintype.sum_option]
  have hsame : (∑ q ∈ Finset.univ.erase p, total i (M.refinedCells p out (some q))) =
      ∑ q ∈ Finset.univ.erase p, total i (M.cells q) := by
    exact Finset.sum_congr rfl fun q hq => by
      simp [refinedCells, Finset.ne_of_mem_erase hq]
  unfold rowTotal
  rw [← Finset.sum_erase_add Finset.univ (fun q => total i (M.refinedCells p out (some q)))
    (Finset.mem_univ p), hsame,
    ← Finset.sum_erase_add Finset.univ (fun q => total i (M.cells q)) (Finset.mem_univ p)]
  simp only [refinedCells, if_true]
  linarith only [conserves i]

theorem refined_rowTotal {v : Fin k → Valuation} {p : P} {owner : Fin k} {out}
    (actual : spec v owner (total owner (M.cells p) / 2) (M.cells p) out) (i : Fin k) :
    (∑ q, total i (M.refinedCells p out q)) = M.rowTotal i :=
  M.refined_rowTotal_of_conservation actual.2.2.2.2 i

structure HalvingLedger (M : ChartTable k P) (p : P) (owner : Fin k)
    (out : List (Cell k) × List (Cell k)) : Prop where
  left_nonneg : ∀ i, 0 ≤ total i out.1
  right_nonneg : ∀ i, 0 ≤ total i out.2
  conserves : ∀ i, total i out.1 + total i out.2 = total i (M.cells p)
  halves : total owner out.1 = total owner (M.cells p) / 2

omit [DecidableEq P] in
theorem halvingLedger_of_spec {v : Fin k → Valuation} {p : P} {owner : Fin k} {out}
    (actual : spec v owner (total owner (M.cells p) / 2) (M.cells p) out) :
    M.HalvingLedger p owner out :=
  ⟨fun i => total_nonneg v out.1 actual.1 i, fun i => total_nonneg v out.2 actual.2.1 i,
    actual.2.2.2.2, actual.2.2.2.1⟩

def refineWithLedger {p : P} {owner : Fin k} {out}
    (ledger : M.HalvingLedger p owner out) :
    ChartTable k (Option P) where
  cells := M.refinedCells p out
  row_pos i := by rw [M.refined_rowTotal_of_conservation ledger.conserves]; exact M.row_pos i
  cell_nonneg i q := by
    cases q with
    | none => exact ledger.left_nonneg i
    | some q =>
      by_cases h : q = p
      · simpa [refinedCells, h] using ledger.right_nonneg i
      · simpa [refinedCells, h] using M.cell_nonneg i q

def refine {v : Fin k → Valuation} {p : P} {owner : Fin k} {out}
    (actual : spec v owner (total owner (M.cells p) / 2) (M.cells p) out) :
    ChartTable k (Option P) :=
  M.refineWithLedger (M.halvingLedger_of_spec actual)

theorem refine_sound {v : Fin k → Valuation} {p : P} {owner : Fin k} {out}
    (actual : spec v owner (total owner (M.cells p) / 2) (M.cells p) out)
    (ledger : ∀ q, Sound v (M.cells q)) (q : Option P) :
    Sound v ((M.refine actual).cells q) := by
  cases q with
  | none => exact actual.1
  | some q =>
    by_cases h : q = p
    · simpa [refine, refineWithLedger, refinedCells, h] using actual.2.1
    · simpa [refine, refineWithLedger, refinedCells, h] using ledger q

/-- Splitting a cell preserves every additive observation of the entire
bank, including the occupancy count of an arbitrary physical point. -/
theorem refine_content {A : Type*} [AddCommMonoid A]
    {v : Fin k → Valuation} {p : P} {owner : Fin k} {out}
    (actual : spec v owner (total owner (M.cells p) / 2) (M.cells p) out)
    (w : Content A) :
    (∑ q, w.cells ((M.refine actual).cells q)) = ∑ q, w.cells (M.cells q) := by
  change (∑ q, w.cells (M.refinedCells p out q)) = _
  rw [Fintype.sum_option]
  have hsame : (∑ q ∈ Finset.univ.erase p, w.cells (M.refinedCells p out (some q))) =
      ∑ q ∈ Finset.univ.erase p, w.cells (M.cells q) := by
    exact Finset.sum_congr rfl fun q hq => by simp [refinedCells, Finset.ne_of_mem_erase hq]
  have hcontent : w.cells out.1 + w.cells out.2 = w.cells (M.cells p) :=
    actual.2.2.1.conserves w
  rw [← Finset.sum_erase_add Finset.univ (fun q => w.cells (M.refinedCells p out (some q)))
    (Finset.mem_univ p), hsame,
    ← Finset.sum_erase_add Finset.univ (fun q => w.cells (M.cells q)) (Finset.mem_univ p)]
  simp only [refinedCells, if_true, ← hcontent]
  ac_rfl

/-- Recorded physical data produce exactly the child table in the
market's split-gain theorem. -/
theorem refine_numeric {v : Fin k → Valuation} {p : P} {owner : Fin k} {out}
    (actual : spec v owner (total owner (M.cells p) / 2) (M.cells p) out)
    (i : Fin k) (q : Option P) :
    (M.refine actual).numeric.raw i q =
      (M.numeric.split p (M.leftRaw out) (M.leftRaw_nonneg actual) (M.leftRaw_le actual)).raw i q := by
  have htotal : (M.refine actual).rowTotal i = M.rowTotal i :=
    M.refined_rowTotal actual i
  cases q with
  | none =>
    change total i out.1 / (M.refine actual).rowTotal i = _
    rw [htotal]
    rfl
  | some q =>
    by_cases h : q = p
    · subst q
      change total i (if p = p then out.2 else M.cells p) / (M.refine actual).rowTotal i =
        total i (M.cells p) / M.rowTotal i - if p = p then M.leftRaw out i else 0
      simp only [if_true, htotal, leftRaw, ← sub_div]
      exact congrArg (fun z : ℝ => z / M.rowTotal i) (by linarith only [actual.2.2.2.2 i])
    · change total i (if q = p then out.2 else M.cells q) / (M.refine actual).rowTotal i =
        total i (M.cells q) / M.rowTotal i - if q = p then M.leftRaw out i else 0
      simp [h, htotal]

end ChartTable
end
end Cake.Cubic.Market
