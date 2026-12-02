import CakeCutting.WIP.DetLB.Basic
import CakeCutting.LowerBoundDet

/-!
# Group grids (paper: "Balances", Lemma `detlb:smooth-realization`)

A group grid is a finite family of cells `[lo i, hi i]` (`i < N`, cell identities are the indices)
partitioning `[0,1]`, with balances `bal i`.  A member with sign `σ` values a cell as
`|C| + σ β(C)`; her cumulative function is `Vσ G σ x = clamp01 x + σ Ψ x`, where `Ψ` has slope
`bal i / len i` on cell `i` (a step density).

Main facts: `cut` (split a cell, transfer `h` to the new cell) preserves well-formedness,
preserves `Ψ` at old grid points, the cell formula, ratio bounds (`cut_ratio`, via
`cell_split_bounds`), and the realization is a valuation in the hard class (`realize`).
-/

namespace CakeCutting.DetLB

open CakeCutting.Model Finset

structure GGrid where
  N : ℕ
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  bal : ℕ → ℝ

namespace GGrid

def len (G : GGrid) (i : ℕ) : ℝ := G.hi i - G.lo i

/-- Well-formed grid: cells inside `[0,1]`, nondegenerate, disjoint, covering `[0,1]`
(as `Σ ov = clamp01`), balances summing to zero. -/
structure WF (G : GGrid) : Prop where
  bounds : ∀ i < G.N, 0 ≤ G.lo i ∧ G.lo i < G.hi i ∧ G.hi i ≤ 1
  disj : ∀ i < G.N, ∀ j < G.N, i ≠ j → G.hi i ≤ G.lo j ∨ G.hi j ≤ G.lo i
  cover : ∀ x, ∑ i ∈ range G.N, ov (G.lo i) (G.hi i) x = clamp01 x
  bsum : ∑ i ∈ range G.N, G.bal i = 0

/-- Grid point: in `[0,1]` and not strictly inside any cell. -/
def IsGP (G : GGrid) (y : ℝ) : Prop := 0 ≤ y ∧ y ≤ 1 ∧ ∀ i < G.N, y ≤ G.lo i ∨ G.hi i ≤ y

/-- The cumulative balance function. -/
noncomputable def Ψ (G : GGrid) (x : ℝ) : ℝ :=
  ∑ i ∈ range G.N, G.bal i / G.len i * ov (G.lo i) (G.hi i) x

/-- Cumulative function of a member with sign `σ`. -/
noncomputable def Vσ (G : GGrid) (σ : ℝ) (x : ℝ) : ℝ := clamp01 x + σ * G.Ψ x

/-- All cell ratios `|β|/|C|` are at most `A`. -/
def RatioLe (G : GGrid) (A : ℝ) : Prop := ∀ i < G.N, |G.bal i| ≤ A * G.len i

/-- The one-cell grid `[0,1]` with zero balance. -/
def triv : GGrid := ⟨1, fun _ => 0, fun _ => 1, fun _ => 0⟩

/-- Split cell `i` at `y`; the new cell (id `N`) is the right part if `right`, else the left part;
it receives balance `h` from cell `i`. -/
def cut (G : GGrid) (i : ℕ) (y : ℝ) (right : Bool) (h : ℝ) : GGrid where
  N := G.N + 1
  lo := fun j => if j = G.N then (if right then y else G.lo i)
    else if j = i then (if right then G.lo i else y) else G.lo j
  hi := fun j => if j = G.N then (if right then G.hi i else y)
    else if j = i then (if right then y else G.hi i) else G.hi j
  bal := fun j => if j = G.N then h else if j = i then G.bal i - h else G.bal j

variable {G : GGrid}

lemma triv_WF : triv.WF where
  bounds := by intro i hi; simp [triv]
  disj := by intro i hi j hj hij; simp [triv] at hi hj; omega
  cover := by intro x; simp only [triv, range_one, sum_singleton]; exact
    (by rcases le_total x 0 with h | h
        · rw [ov_of_le zero_le_one h]; unfold clamp01; rw [max_eq_left ((min_le_left _ _).trans h)]
        · rcases le_total x 1 with h' | h'
          · rw [ov_of_mem h h', clamp01_of_mem h h']; ring
          · rw [ov_of_ge zero_le_one h']; unfold clamp01; rw [min_eq_right h']; norm_num)
  bsum := by simp [triv]

lemma triv_Ψ (x : ℝ) : triv.Ψ x = 0 := by simp [Ψ, triv]

lemma WF.len_pos (hG : G.WF) {i : ℕ} (hi : i < G.N) : 0 < G.len i := by
  have := hG.bounds i hi; unfold len; linarith

lemma WF.lo_GP (hG : G.WF) {i : ℕ} (hi : i < G.N) : G.IsGP (G.lo i) := by
  obtain ⟨h1, h2, h3⟩ := hG.bounds i hi
  refine ⟨h1, by linarith, fun j hj => ?_⟩
  by_cases hij : i = j
  · subst hij; left; exact le_rfl
  · rcases hG.disj i hi j hj hij with h | h
    · left; linarith
    · right; exact h

lemma WF.hi_GP (hG : G.WF) {i : ℕ} (hi : i < G.N) : G.IsGP (G.hi i) := by
  obtain ⟨h1, h2, h3⟩ := hG.bounds i hi
  refine ⟨by linarith, h3, fun j hj => ?_⟩
  by_cases hij : i = j
  · subst hij; right; exact le_rfl
  · rcases hG.disj i hi j hj hij with h | h
    · left; exact h
    · right; linarith

lemma zero_GP (hG : G.WF) : G.IsGP 0 :=
  ⟨le_rfl, zero_le_one, fun i hi => Or.inl (hG.bounds i hi).1⟩

lemma one_GP (hG : G.WF) : G.IsGP 1 :=
  ⟨zero_le_one, le_rfl, fun i hi => Or.inr (hG.bounds i hi).2.2⟩

/-! ### `Ψ` -/

lemma Ψ_clamp (hG : G.WF) (x : ℝ) : G.Ψ (clamp01 x) = G.Ψ x := by
  unfold Ψ; apply sum_congr rfl; intro i hi
  have := hG.bounds i (mem_range.mp hi)
  rw [ov_clamp this.1 this.2.1.le this.2.2]

lemma Ψ_zero (hG : G.WF) : G.Ψ 0 = 0 := by
  unfold Ψ; apply sum_eq_zero; intro i hi
  have := hG.bounds i (mem_range.mp hi)
  rw [ov_of_le this.2.1.le this.1]; ring

lemma Ψ_one (hG : G.WF) : G.Ψ 1 = 0 := by
  unfold Ψ
  rw [← hG.bsum]; apply sum_congr rfl; intro i hi
  have := hG.bounds i (mem_range.mp hi)
  rw [ov_of_ge this.2.1.le this.2.2]
  have : G.len i ≠ 0 := (hG.len_pos (mem_range.mp hi)).ne'
  unfold len at this ⊢; field_simp

lemma Ψ_continuous : Continuous G.Ψ := by
  unfold Ψ
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (ov_continuous _ _))

/-- Cell formula: `Ψ` is affine on each cell, with slope `bal / len`. -/
lemma Ψ_cell (hG : G.WF) {i : ℕ} (hi : i < G.N) {x : ℝ} (h1 : G.lo i ≤ x) (h2 : x ≤ G.hi i) :
    G.Ψ x = G.Ψ (G.lo i) + G.bal i / G.len i * (x - G.lo i) := by
  unfold Ψ
  rw [← sum_erase_add _ _ (mem_range.mpr hi), ← sum_erase_add _ _ (mem_range.mpr hi)]
  have hb := hG.bounds i hi
  rw [ov_of_mem h1 h2, ov_of_le hb.2.1.le le_rfl]
  have : ∑ j ∈ (range G.N).erase i, G.bal j / G.len j * ov (G.lo j) (G.hi j) x =
      ∑ j ∈ (range G.N).erase i, G.bal j / G.len j * ov (G.lo j) (G.hi j) (G.lo i) := by
    apply sum_congr rfl; intro j hj
    obtain ⟨hji, hj⟩ := mem_erase.mp hj
    have hj := mem_range.mp hj
    have hbj := hG.bounds j hj
    rcases hG.disj j hj i hi hji with h | h
    · rw [ov_of_ge hbj.2.1.le (h.trans h1), ov_of_ge hbj.2.1.le h]
    · rw [ov_of_le hbj.2.1.le (h2.trans h), ov_of_le hbj.2.1.le (hb.2.1.le.trans h)]
  rw [this]; ring

lemma Ψ_hi (hG : G.WF) {i : ℕ} (hi : i < G.N) : G.Ψ (G.hi i) = G.Ψ (G.lo i) + G.bal i := by
  rw [Ψ_cell hG hi (hG.bounds i hi).2.1.le le_rfl]
  have := (hG.len_pos hi).ne'
  unfold len at this ⊢; field_simp

/-- Lipschitz bound from ratio bounds. -/
lemma Ψ_lip (hG : G.WF) {A : ℝ} (hA : G.RatioLe A) {x y : ℝ} (hxy : x ≤ y) :
    |G.Ψ y - G.Ψ x| ≤ A * (clamp01 y - clamp01 x) := by
  unfold Ψ
  rw [← sum_sub_distrib, ← hG.cover y, ← hG.cover x, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  have hi := mem_range.mp hi
  have hl := hG.len_pos hi
  rw [← mul_sub, abs_mul, abs_of_nonneg (ov_sub_nonneg hxy)]
  apply mul_le_mul_of_nonneg_right _ (ov_sub_nonneg hxy)
  rw [abs_div, abs_of_pos hl, div_le_iff₀ hl]
  exact hA i hi

/-! ### Cutting -/

section Cut

variable {i : ℕ} {y : ℝ} {right : Bool} {h : ℝ}

lemma cut_N : (G.cut i y right h).N = G.N + 1 := rfl

lemma cut_lo_new : (G.cut i y right h).lo G.N = if right then y else G.lo i := by simp [cut]
lemma cut_hi_new : (G.cut i y right h).hi G.N = if right then G.hi i else y := by simp [cut]
lemma cut_bal_new : (G.cut i y right h).bal G.N = h := by simp [cut]
lemma cut_lo_old (hiN : i ≠ G.N) : (G.cut i y right h).lo i = if right then G.lo i else y := by
  simp [cut, hiN]
lemma cut_hi_old (hiN : i ≠ G.N) : (G.cut i y right h).hi i = if right then y else G.hi i := by
  simp [cut, hiN]
lemma cut_bal_old (hiN : i ≠ G.N) : (G.cut i y right h).bal i = G.bal i - h := by
  simp [cut, hiN]
lemma cut_lo_ne {j : ℕ} (hjN : j ≠ G.N) (hji : j ≠ i) : (G.cut i y right h).lo j = G.lo j := by
  simp [cut, hjN, hji]
lemma cut_hi_ne {j : ℕ} (hjN : j ≠ G.N) (hji : j ≠ i) : (G.cut i y right h).hi j = G.hi j := by
  simp [cut, hjN, hji]
lemma cut_bal_ne {j : ℕ} (hjN : j ≠ G.N) (hji : j ≠ i) : (G.cut i y right h).bal j = G.bal j := by
  simp [cut, hjN, hji]

/-- Case split on the cells of a cut grid. -/
lemma cut_cases {j : ℕ} (hj : j < G.N + 1) :
    j = G.N ∨ j = i ∨ (j ≠ G.N ∧ j ≠ i ∧ j < G.N) := by
  by_cases h1 : j = G.N
  · exact Or.inl h1
  · by_cases h2 : j = i
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨h1, h2, by omega⟩)

/-- Sum over a cut grid: the new cell, the shrunk cell, and the others. -/
lemma cut_sum (hi : i < G.N) (f : ℕ → ℝ) :
    ∑ j ∈ range (G.N + 1), f j = ∑ j ∈ (range G.N).erase i, f j + f i + f G.N := by
  rw [sum_range_succ, sum_erase_add _ _ (mem_range.mpr hi)]

lemma cut_WF (hG : G.WF) (hi : i < G.N) (hy1 : G.lo i < y) (hy2 : y < G.hi i) :
    (G.cut i y right h).WF := by
  have hb := hG.bounds i hi
  have hiN : i ≠ G.N := hi.ne
  constructor
  · intro j hj
    rcases cut_cases (i := i) hj with rfl | rfl | ⟨h1, h2, h3⟩
    · rw [cut_lo_new, cut_hi_new]; cases right <;> simp <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rw [cut_lo_old hiN, cut_hi_old hiN]; cases right <;> simp <;>
        refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rw [cut_lo_ne h1 h2, cut_hi_ne h1 h2]; exact hG.bounds j h3
  · intro j hj j' hj' hjj'
    have key : ∀ j < G.N, j ≠ i → G.hi j ≤ G.lo i ∨ G.hi i ≤ G.lo j :=
      fun j hj hji => (hG.disj j hj i hi hji).imp id id
    rcases cut_cases (i := i) hj' with e' | e' | ⟨h1', h2', h3'⟩ <;>
      rcases cut_cases (i := i) hj with e | e | ⟨h1, h2, h3⟩ <;>
      (try rw [e] at hjj' ⊢) <;> (try rw [e'] at hjj' ⊢)
    · exact absurd rfl hjj'
    · rw [cut_lo_new, cut_hi_new, cut_lo_old hiN, cut_hi_old hiN]; cases right <;> simp
    · rw [cut_lo_new, cut_hi_new, cut_lo_ne h1 h2, cut_hi_ne h1 h2]
      rcases key j h3 h2 with h' | h' <;> cases right <;> simp <;>
        first | (left; linarith) | (right; linarith)
    · rw [cut_lo_new, cut_hi_new, cut_lo_old hiN, cut_hi_old hiN]; cases right <;> simp
    · exact absurd rfl hjj'
    · rw [cut_lo_old hiN, cut_hi_old hiN, cut_lo_ne h1 h2, cut_hi_ne h1 h2]
      rcases key j h3 h2 with h' | h' <;> cases right <;> simp <;>
        first | (left; linarith) | (right; linarith)
    · rw [cut_lo_new, cut_hi_new, cut_lo_ne h1' h2', cut_hi_ne h1' h2']
      have hb' := hG.bounds j' h3'
      rcases key j' h3' h2' with h' | h' <;> cases right <;> simp <;>
        first | (left; linarith) | (right; linarith)
    · rw [cut_lo_old hiN, cut_hi_old hiN, cut_lo_ne h1' h2', cut_hi_ne h1' h2']
      rcases key j' h3' h2' with h' | h' <;> cases right <;> simp <;>
        first | (left; linarith) | (right; linarith)
    · rw [cut_lo_ne h1 h2, cut_hi_ne h1 h2, cut_lo_ne h1' h2', cut_hi_ne h1' h2']
      exact hG.disj j h3 j' h3' hjj'
  · intro x
    rw [← hG.cover x, cut_N, cut_sum hi, ← sum_erase_add _ _ (mem_range.mpr hi)]
    rw [cut_lo_new, cut_hi_new, cut_lo_old hiN, cut_hi_old hiN]
    have : ∑ j ∈ (range G.N).erase i, ov ((G.cut i y right h).lo j) ((G.cut i y right h).hi j) x =
        ∑ j ∈ (range G.N).erase i, ov (G.lo j) (G.hi j) x := by
      apply sum_congr rfl; intro j hj
      obtain ⟨hji, hj⟩ := mem_erase.mp hj
      rw [cut_lo_ne (mem_range.mp hj).ne hji, cut_hi_ne (mem_range.mp hj).ne hji]
    rw [this, ov_split hy1.le hy2.le (x := x)]
    cases right <;> simp <;> ring
  · rw [cut_N, cut_sum hi, ← hG.bsum, ← sum_erase_add _ _ (mem_range.mpr hi),
      cut_bal_new, cut_bal_old hiN]
    have : ∑ j ∈ (range G.N).erase i, (G.cut i y right h).bal j =
        ∑ j ∈ (range G.N).erase i, G.bal j := by
      apply sum_congr rfl; intro j hj
      obtain ⟨hji, hj⟩ := mem_erase.mp hj
      rw [cut_bal_ne (mem_range.mp hj).ne hji]
    rw [this]; ring

/-- Old grid points stay grid points. -/
lemma cut_GP (hi : i < G.N) (hy1 : G.lo i < y) (hy2 : y < G.hi i) {z : ℝ}
    (hz : G.IsGP z) : (G.cut i y right h).IsGP z := by
  obtain ⟨hz0, hz1, hz⟩ := hz
  have hiN : i ≠ G.N := hi.ne
  refine ⟨hz0, hz1, fun j hj => ?_⟩
  rcases cut_cases (i := i) hj with rfl | rfl | ⟨h1, h2, h3⟩
  · rw [cut_lo_new, cut_hi_new]
    rcases hz i hi with h' | h' <;> cases right <;> simp <;>
      first | (left; linarith) | (right; linarith)
  · rw [cut_lo_old hiN, cut_hi_old hiN]
    rcases hz j hi with h' | h' <;> cases right <;> simp <;>
      first | (left; linarith) | (right; linarith)
  · rw [cut_lo_ne h1 h2, cut_hi_ne h1 h2]; exact hz j h3

/-- The cut point is a grid point. -/
lemma cut_GP_new (hG : G.WF) (hi : i < G.N) (hy1 : G.lo i < y) (hy2 : y < G.hi i) :
    (G.cut i y right h).IsGP y := by
  have hb := hG.bounds i hi
  have hiN : i ≠ G.N := hi.ne
  refine ⟨by linarith, by linarith, fun j hj => ?_⟩
  rcases cut_cases (i := i) hj with rfl | rfl | ⟨h1, h2, h3⟩
  · rw [cut_lo_new, cut_hi_new]; cases right <;> simp
  · rw [cut_lo_old hiN, cut_hi_old hiN]; cases right <;> simp
  · rw [cut_lo_ne h1 h2, cut_hi_ne h1 h2]
    rcases hG.disj j h3 i hi h2 with h' | h'
    · right; linarith
    · left; linarith

/-- `Ψ` is unchanged at old grid points. -/
lemma cut_Ψ (hG : G.WF) (hi : i < G.N) (hy1 : G.lo i < y) (hy2 : y < G.hi i) {z : ℝ}
    (hz : G.IsGP z) : (G.cut i y right h).Ψ z = G.Ψ z := by
  have hb := hG.bounds i hi
  have hiN : i ≠ G.N := hi.ne
  unfold Ψ len
  rw [cut_N, cut_sum hi, ← sum_erase_add _ _ (mem_range.mpr hi)]
  rw [cut_lo_new, cut_hi_new, cut_lo_old hiN, cut_hi_old hiN, cut_bal_new, cut_bal_old hiN]
  have : ∑ j ∈ (range G.N).erase i, (G.cut i y right h).bal j /
        ((G.cut i y right h).hi j - (G.cut i y right h).lo j) *
        ov ((G.cut i y right h).lo j) ((G.cut i y right h).hi j) z =
      ∑ j ∈ (range G.N).erase i, G.bal j / (G.hi j - G.lo j) * ov (G.lo j) (G.hi j) z := by
    apply sum_congr rfl; intro j hj
    obtain ⟨hji, hj⟩ := mem_erase.mp hj
    rw [cut_lo_ne (mem_range.mp hj).ne hji, cut_hi_ne (mem_range.mp hj).ne hji,
      cut_bal_ne (mem_range.mp hj).ne hji]
  rw [this]
  have hd1 : G.hi i - y ≠ 0 := by linarith
  have hd2 : y - G.lo i ≠ 0 := by linarith
  have hd3 : G.hi i - G.lo i ≠ 0 := by linarith
  rcases hz.2.2 i hi with h' | h'
  · rw [ov_of_le hb.2.1.le h']
    cases right <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
      rw [ov_of_le (by linarith) (by linarith), ov_of_le (by linarith) (by linarith)] <;> ring
  · rw [ov_of_ge hb.2.1.le h']
    cases right <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
      rw [ov_of_ge (by linarith) (by linarith), ov_of_ge (by linarith) (by linarith)] <;>
      field_simp <;> ring

lemma cut_Vσ (hG : G.WF) (hi : i < G.N) (hy1 : G.lo i < y) (hy2 : y < G.hi i) (σ : ℝ) {z : ℝ}
    (hz : G.IsGP z) : (G.cut i y right h).Vσ σ z = G.Vσ σ z := by
  unfold Vσ; rw [cut_Ψ hG hi hy1 hy2 hz]

/-- Value at the new point when the new cell is on the right. -/
lemma cut_Ψ_right (hG : G.WF) (hi : i < G.N) (hy1 : G.lo i < y) (hy2 : y < G.hi i) :
    (G.cut i y true h).Ψ y = G.Ψ (G.hi i) - h := by
  have hG' := cut_WF (right := true) (h := h) hG hi hy1 hy2
  have hN : G.N < (G.cut i y true h).N := by simp [cut_N]
  have := Ψ_hi hG' hN
  rw [cut_lo_new, cut_hi_new, cut_bal_new] at this
  simp only [ite_true] at this
  rw [cut_Ψ hG hi hy1 hy2 (hG.hi_GP hi)] at this
  linarith

/-- Value at the new point when the new cell is on the left. -/
lemma cut_Ψ_left (hG : G.WF) (hi : i < G.N) (hy1 : G.lo i < y) (hy2 : y < G.hi i) :
    (G.cut i y false h).Ψ y = G.Ψ (G.lo i) + h := by
  have hG' := cut_WF (right := false) (h := h) hG hi hy1 hy2
  have hN : G.N < (G.cut i y false h).N := by simp [cut_N]
  have := Ψ_hi hG' hN
  rw [cut_lo_new, cut_hi_new, cut_bal_new] at this
  simp only [Bool.false_eq_true, ite_false] at this
  rw [cut_Ψ hG hi hy1 hy2 (hG.lo_GP hi)] at this
  linarith

/-- Ratio bound after a split (paper: proof of `detlb:smooth-realization`). The new cell has
length `ℓ`, the transferred amount is `0 ≤ h ≤ η s`, with `(1-η)s ≤ ℓ ≤ (1+η)s` and
`s ≤ (1+A)d/2`. -/
lemma cut_ratio (hG : G.WF) (hi : i < G.N)
    {A η s ℓ : ℝ} (hA0 : 0 ≤ A) (hA : A < 1 / 4) (hη0 : 0 < η) (hη : η < 1 / 5)
    (hR : G.RatioLe A) (hs0 : 0 < s) (hs : s ≤ (1 + A) * G.len i / 2)
    (hℓ1 : (1 - η) * s ≤ ℓ) (hℓ2 : ℓ ≤ (1 + η) * s)
    (hℓ : ℓ = if right then G.hi i - y else y - G.lo i)
    (hh0 : 0 ≤ h) (hhs : h ≤ η * s) :
    (G.cut i y right h).RatioLe (4 * (A + η)) := by
  have hiN : i ≠ G.N := hi.ne
  have hd := hG.len_pos hi
  have hβ : |G.bal i| ≤ A * G.len i := hR i hi
  have hsd : s ≤ G.len i := by nlinarith
  have hβ' : |G.bal i - h| ≤ A * G.len i + η * G.len i := by
    calc |G.bal i - h| ≤ |G.bal i| + |h| := abs_sub _ _
      _ ≤ A * G.len i + η * G.len i := by
        rw [abs_of_nonneg hh0]; nlinarith
  obtain ⟨_, hrem, hsplit⟩ := LowerBoundDet.cell_split_bounds hd hβ hA hη0 hη hs0 hs hℓ1 hℓ2 hβ'
  intro j hj
  unfold len
  rcases cut_cases (i := i) hj with rfl | rfl | ⟨h1, h2, h3⟩
  · rw [cut_lo_new, cut_hi_new, cut_bal_new]
    have hℓ' : (if right = true then G.hi i else y) - (if right = true then y else G.lo i) = ℓ := by
      rw [hℓ]; cases right <;> simp
    rw [hℓ', abs_of_nonneg hh0]
    have : η * s ≤ 4 * η * ℓ := by nlinarith
    nlinarith
  · rw [cut_lo_old hiN, cut_hi_old hiN, cut_bal_old hiN]
    have hrem' : (if right = true then y else G.hi j) - (if right = true then G.lo j else y) =
        G.len j - ℓ := by
      rw [hℓ]; unfold len; cases right <;> simp <;> ring
    rw [hrem']
    have hpos : 0 < G.len j - ℓ := by linarith
    rwa [div_le_iff₀ hpos] at hsplit
  · rw [cut_lo_ne h1 h2, cut_hi_ne h1 h2, cut_bal_ne h1 h2]
    have := hR j h3
    unfold len at this
    have h3 := (hG.bounds j h3)
    nlinarith

end Cut

/-! ### Realization -/

lemma RatioLe.mono {A A' : ℝ} (h : G.RatioLe A) (hA : A ≤ A') (hG : G.WF) : G.RatioLe A' :=
  fun i hi => (h i hi).trans (mul_le_mul_of_nonneg_right hA (hG.len_pos hi).le)

lemma Vσ_band (hG : G.WF) {A σ : ℝ} (hA : G.RatioLe A) (hσ : |σ| ≤ 1) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    (1 - A) * (y - x) ≤ G.Vσ σ y - G.Vσ σ x ∧ G.Vσ σ y - G.Vσ σ x ≤ (1 + A) * (y - x) := by
  have hl := Ψ_lip hG hA hxy
  rw [clamp01_of_mem (hx.trans hxy) hy, clamp01_of_mem hx (hxy.trans hy)] at hl
  unfold Vσ
  rw [clamp01_of_mem (hx.trans hxy) hy, clamp01_of_mem hx (hxy.trans hy)]
  have h1 : |σ * (G.Ψ y - G.Ψ x)| ≤ A * (y - x) := by
    rw [abs_mul]
    calc |σ| * |G.Ψ y - G.Ψ x| ≤ 1 * |G.Ψ y - G.Ψ x| :=
          mul_le_mul_of_nonneg_right hσ (abs_nonneg _)
      _ ≤ A * (y - x) := by linarith
  have h2 := abs_le.mp h1
  constructor <;> nlinarith [h2.1, h2.2]

lemma clamp01_continuous : Continuous clamp01 := by unfold clamp01; fun_prop

/-- The realized valuation of a member with sign `σ`. -/
noncomputable def realize (G : GGrid) (hG : G.WF) (σ : ℝ) {A : ℝ} (hA : G.RatioLe A)
    (hA1 : A < 1) (hσ : |σ| ≤ 1) : Valuation :=
  mkVal (G.Vσ σ) (clamp01_continuous.add (continuous_const.mul Ψ_continuous))
    (by intro x; unfold Vσ; rw [Ψ_clamp hG]
        unfold clamp01; congr 1
        rcases le_total x 0 with h | h
        · rw [max_eq_left ((min_le_left _ _).trans h), min_eq_left zero_le_one, max_self]
        · rcases le_total x 1 with h' | h'
          · rw [min_eq_left h', max_eq_right h, min_eq_left h', max_eq_right h]
          · rw [min_eq_right h', max_eq_right zero_le_one, min_self, max_eq_right zero_le_one])
    (by unfold Vσ; rw [Ψ_zero hG, clamp01_of_mem le_rfl zero_le_one]; ring)
    (by unfold Vσ; rw [Ψ_one hG, clamp01_of_mem zero_le_one le_rfl]; ring)
    (by intro x y hx hxy hy
        have := (Vσ_band hG hA hσ hx hxy hy).1
        have : 0 ≤ (1 - A) * (y - x) := mul_nonneg (by linarith) (by linarith)
        linarith)

lemma realize_V (G : GGrid) (hG : G.WF) (σ : ℝ) {A : ℝ} (hA : G.RatioLe A)
    (hA1 : A < 1) (hσ : |σ| ≤ 1) (x : ℝ) : (G.realize hG σ hA hA1 hσ).V x = G.Vσ σ x := rfl

lemma realize_stepVal (G : GGrid) (hG : G.WF) (σ : ℝ) {A : ℝ} (hA : G.RatioLe A)
    (hA1 : A < 1) (hσ : |σ| ≤ 1) : StepVal (G.realize hG σ hA hA1 hσ) := by
  refine ⟨(List.range G.N).map (fun i => (G.lo i, G.hi i, σ * (G.bal i / G.len i))), ?_, ?_⟩
  · intro t ht
    simp only [List.mem_map, List.mem_range] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    have := hG.bounds i hi
    exact ⟨this.1, this.2.1.le, this.2.2⟩
  · intro x
    rw [realize_V]
    unfold Vσ Ψ boxSum
    congr 1
    rw [List.map_map, mul_sum, ← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
    apply sum_congr rfl; intro i _
    simp only [Function.comp]; ring

lemma realize_band (G : GGrid) (hG : G.WF) (σ : ℝ) {A : ℝ} (hA : G.RatioLe A)
    (hA1 : A < 1) (hσ : |σ| ≤ 1) {ε : ℝ} (hAε : A < ε) :
    Band ε (G.realize hG σ hA hA1 hσ) := by
  refine ⟨ε - A, by linarith, fun x y hx hxy hy => ?_⟩
  rw [realize_V, realize_V]
  have := Vσ_band hG hA hσ hx hxy hy
  constructor <;> [linarith [this.1]; linarith [this.2]]

/-- On grid points, `Vσ` is the cumulative cell value; in particular strict monotonicity. -/
lemma Vσ_strictMono (hG : G.WF) {A σ : ℝ} (hA : G.RatioLe A) (hA1 : A < 1) (hσ : |σ| ≤ 1) :
    StrictMonoOn (G.Vσ σ) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have := (Vσ_band hG hA hσ hx.1 hxy.le hy.2).1
  have : 0 < (1 - A) * (y - x) := mul_pos (by linarith) (by linarith)
  linarith

lemma Vσ_cell (hG : G.WF) {i : ℕ} (hi : i < G.N) (σ : ℝ) :
    G.Vσ σ (G.hi i) - G.Vσ σ (G.lo i) = G.len i + σ * G.bal i := by
  unfold Vσ
  have hb := hG.bounds i hi
  rw [clamp01_of_mem (by linarith) hb.2.2, clamp01_of_mem hb.1 (by linarith), Ψ_hi hG hi]
  unfold len; ring

end GGrid

end CakeCutting.DetLB
