import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Sparse fractional plans and the error estimates of Appendix A. Coordinate
columns encode a cell sum and the values of one color to each representative. -/
namespace Cake.NearCubic.Rounding
open Finset
noncomputable section

/-- Compress a nonnegative representation without inventing a new column. The extra
one in Carathéodory's bound is harmless for the number of queries. -/
theorem sparse_columns {D E : Type*} [Fintype D] [Fintype E]
    (col : D → E → ℝ) (w : D → ℝ) (hw : ∀ i, 0 ≤ w i) (positive : 0 < ∑ i, w i) :
    ∃ (n : ℕ) (idx : Fin n → D) (weights : Fin n → ℝ),
      n ≤ Fintype.card E + 1 ∧ (∀ i, 0 < weights i) ∧
      (∀ e, ∑ i, weights i * col (idx i) e = ∑ i, w i * col i e) := by
  classical
  let W := ∑ i, w i
  have hW : 0 < W := positive
  let z := ∑ i, (w i / W) • col i
  have hz : z ∈ convexHull ℝ (Set.range col) := by
    apply mem_convexHull_of_exists_fintype (fun i => w i / W) col
    · intro i; exact div_nonneg (hw _) positive.le
    · rw [← Finset.sum_div, div_self hW.ne']
    · exact fun i => ⟨i,rfl⟩
    · rfl
  obtain ⟨I, inst, points, coeff, mem, ind, pos, _, represent⟩ :=
    eq_pos_convex_span_of_mem_convexHull hz
  choose select hselect using (fun i : I => mem (Set.mem_range_self i))
  let e := (Fintype.equivFin I).symm
  have bound := ind.card_le_finrank_succ
  refine ⟨_, fun i => select (e i), fun i => W * coeff (e i), ?_, fun i => mul_pos hW (pos _), ?_⟩
  · have h := (vectorSpan ℝ (Set.range points)).finrank_le
    have h' := bound.trans (Nat.add_le_add_right h 1)
    simpa using h'
  · intro j
    have hj := congrFun represent j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, z] at hj
    calc ∑ i, W * coeff (e i) * col (select (e i)) j
        = W * ∑ i, (fun t => coeff t * points t j) (e i) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
          rw [hselect]; ring
      _ = W * ∑ t, (w t / W) * col t j := by rw [e.sum_comp (fun t => coeff t * points t j), hj]
      _ = _ := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
        field_simp

def column {D C R : Type*} [DecidableEq D] [DecidableEq C] (v : R → D → ℝ)
    (dc : D × C) : D ⊕ (R × C) → ℝ
  | .inl d => if dc.1 = d then 1 else 0
  | .inr (r,c) => if dc.2 = c then v r dc.1 else 0

/-- The representative LP step in Appendix A. Its output is a list of positive
(cell,color,mass) atoms, with every cell sum and every representative's color total preserved. -/
theorem representative_plan {D C R : Type*} [Fintype D] [Nonempty D] [Fintype C] [Fintype R] [DecidableEq D] [DecidableEq C]
    (v : R → D → ℝ) (f : D → C → ℝ) (hf : ∀ d c, 0 ≤ f d c) (row : ∀ d, ∑ c, f d c = 1) :
    ∃ (n : ℕ) (dc : Fin n → D × C) (w : Fin n → ℝ),
      n ≤ Fintype.card D + Fintype.card R * Fintype.card C + 1 ∧ (∀ i, 0 < w i) ∧
      (∀ d, ∑ i, (if (dc i).1 = d then w i else 0) = 1) ∧
      ∀ r c, ∑ i, (if (dc i).2 = c then w i * v r (dc i).1 else 0) = ∑ d, f d c * v r d := by
  classical
  have total : 0 < ∑ p : D × C, f p.1 p.2 := by
    rw [Fintype.sum_prod_type]; simp [row, Fintype.card_pos]
  obtain ⟨n, dc, w, bound, pos, eq⟩ := sparse_columns (column v)
    (fun p : D × C => f p.1 p.2) (fun p => hf ..) total
  refine ⟨n, dc, w, by simpa using bound, pos, ?_, ?_⟩
  · intro d
    have h := eq (Sum.inl d)
    simpa [column, Fintype.sum_prod_type, mul_ite, row] using h
  · intro r c
    have h := eq (Sum.inr (r,c))
    simpa [column, Fintype.sum_prod_type, mul_ite] using h

/-- A weighted median is one of the supplied marks. Ties and zero weights are
allowed; its selection only uses the observed positions and weights. -/
theorem median_exists {ι : Type*} [Fintype ι] [Nonempty ι] (mark weight : ι → ℝ)
    (nonneg : ∀ i, 0 ≤ weight i) :
    ∃ m : ι, (∑ i, weight i) / 2 ≤ ∑ i ∈ univ.filter (fun i => mark i ≤ mark m), weight i ∧
      (∑ i, weight i) / 2 ≤ ∑ i ∈ univ.filter (fun i => mark m ≤ mark i), weight i := by
  classical
  let total := ∑ i, weight i
  let below := fun x => ∑ i ∈ univ.filter (fun i => mark i ≤ x), weight i
  let S := univ.filter (fun i => total / 2 ≤ below (mark i))
  obtain ⟨h,_,largest⟩ := univ.exists_max_image mark univ_nonempty
  have all : univ.filter (fun i => mark i ≤ mark h) = univ :=
    Finset.filter_true_of_mem largest
  have half : total / 2 ≤ total := by
    have := Finset.sum_nonneg (s := univ) (fun i _ => nonneg i)
    dsimp [total]; linarith
  have hS : h ∈ S := Finset.mem_filter.mpr ⟨mem_univ _, by simpa [below,all,total] using half⟩
  obtain ⟨m,hm,smallest⟩ := S.exists_min_image mark ⟨h,hS⟩
  refine ⟨m,(mem_filter.mp hm).2,?_⟩
  let strict := univ.filter (fun i => mark i < mark m)
  have little : ∑ i ∈ strict, weight i ≤ total/2 := by
    by_cases has : strict.Nonempty
    · obtain ⟨j,hj,last⟩ := strict.exists_max_image mark has
      have hjm : mark j < mark m := (mem_filter.mp hj).2
      have same : univ.filter (fun i => mark i ≤ mark j) = strict := by
        ext i
        simp only [strict, mem_filter, mem_univ, true_and]
        exact ⟨fun hi => hi.trans_lt hjm, fun hi => last _ (mem_filter.mpr ⟨mem_univ _, hi⟩)⟩
      have notIn : j ∉ S := fun js => (not_le_of_gt hjm) (smallest _ js)
      have notEnough : ¬total / 2 ≤ below (mark j) := fun hj' =>
        notIn (mem_filter.mpr ⟨mem_univ _,hj'⟩)
      simpa [below,same] using (lt_of_not_ge notEnough).le
    · have empty := Finset.not_nonempty_iff_eq_empty.mp has
      have z := Finset.sum_nonneg (s := univ) (fun i _ => nonneg i)
      simp only [empty, Finset.sum_empty]; dsimp [total]; linarith
  have parts := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset ι))
    (fun i => mark i < mark m) weight
  simp only [not_lt] at parts
  change (∑ i ∈ strict, weight i) + _ = total at parts
  change total / 2 ≤ _
  linarith

/-- One weighted-median bisection. The inequalities on the two groups of marks
are precisely the defining median conditions; zero weights need no cut. -/
theorem weighted_median_shrink {ι : Type*} [Fintype ι] (mass left : ι → ℝ)
    (lo hi : Finset ι)
    (left0 : ∀ i, 0 ≤ left i) (leftCap : ∀ i, left i ≤ mass i)
    (lowMarks : ∀ i ∈ lo, mass i / 2 ≤ left i)
    (highMarks : ∀ i ∈ hi, left i ≤ mass i / 2)
    (lowWeight : (∑ i, mass i) / 2 ≤ ∑ i ∈ lo, mass i)
    (highWeight : (∑ i, mass i) / 2 ≤ ∑ i ∈ hi, mass i) :
    (∑ i, left i) ≤ (3/4) * ∑ i, mass i ∧
    (∑ i, (mass i - left i)) ≤ (3/4) * ∑ i, mass i := by
  have l := Finset.sum_le_sum lowMarks
  rw [← Finset.sum_div] at l
  have ll := Finset.sum_le_univ_sum_of_nonneg (s := lo) left0
  have rh : ∀ i ∈ hi, mass i / 2 ≤ mass i - left i := by
    intro i ih; linarith [highMarks i ih]
  have r := Finset.sum_le_sum rh
  rw [← Finset.sum_div] at r
  have rr := Finset.sum_le_univ_sum_of_nonneg (s := hi) (fun i => sub_nonneg.mpr (leftCap i))
  simp only [Finset.sum_sub_distrib] at r rr ⊢
  constructor <;> linarith

/-- Error on a row whose representative's value was preserved by the pivot. -/
theorem represented_error {D : Type*} [Fintype D] (value rep delta : D → ℝ) {ξ : ℝ}
    (close : ∀ d, |value d - rep d| ≤ ξ) (rate : ∀ d, |delta d| ≤ 1)
    (preserved : ∑ d, rep d * delta d = 0) :
    |∑ d, value d * delta d| ≤ Fintype.card D * ξ := by
  calc |∑ d, value d * delta d| = |∑ d, (value d - rep d) * delta d| := by
         simp only [sub_mul, Finset.sum_sub_distrib, preserved, sub_zero]
       _ ≤ ∑ d, |(value d - rep d) * delta d| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ _ : D, ξ := Finset.sum_le_sum fun d _ => by
         rw [abs_mul]; exact (mul_le_mul (close d) (rate d) (abs_nonneg _) ((abs_nonneg _).trans (close d))).trans_eq (mul_one _)
       _ = _ := by simp

end
end Cake.NearCubic.Rounding
