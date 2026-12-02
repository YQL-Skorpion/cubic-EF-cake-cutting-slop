import Cake.Cubic.MarketNonnegative
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A basic feasible transportation flow with explicit support count. -/

namespace Cake.Cubic.Market
open scoped BigOperators
open Classical

noncomputable section

variable {I P : Type*} [Fintype I] [Fintype P]

structure SparseTransport (R : I × P → Prop) (row : I → ℝ) (col : P → ℝ) where
  flow : I → P → ℝ
  nonneg : ∀ i p, 0 ≤ flow i p
  row_sum : ∀ i, ∑ p, flow i p = row i
  col_sum : ∀ p, ∑ i, flow i p = col p
  allowed : ∀ i p, flow i p ≠ 0 → R (i, p)
  support_bound : Fintype.card {e : I × P // 0 < flow e.1 e.2} ≤
    Fintype.card I - 1 + Fintype.card P

/-- Keep all column margins and all row margins except one. The omitted
margin follows by summing all the others. -/
def transportMargins (R : I × P → Prop) (anchor : I) :
    ({e // R e} → ℝ) →ₗ[ℝ] (({i // i ≠ anchor} ⊕ P) → ℝ) :=
  LinearMap.pi fun s =>
    s.elim
      (fun i => ∑ p : P, (LinearMap.proj (i.val, p)).comp (extendColumns R))
      (fun p => ∑ i : I, (LinearMap.proj (i, p)).comp (extendColumns R))

theorem transportMargins_row (R : I × P → Prop) (anchor : I) (x : {e // R e} → ℝ)
    (i : {i // i ≠ anchor}) :
    transportMargins R anchor x (.inl i) = ∑ p, extendColumns R x (i.val, p) := by
  simp [transportMargins, LinearMap.sum_apply]

theorem transportMargins_col (R : I × P → Prop) (anchor : I) (x : {e // R e} → ℝ)
    (p : P) : transportMargins R anchor x (.inr p) = ∑ i, extendColumns R x (i, p) := by
  simp [transportMargins, LinearMap.sum_apply]

/-- If a supported transportation flow exists, a flow with at most
`|I| - 1 + |P|` positive entries exists. -/
theorem nonempty_sparseTransport (R : I × P → Prop) (anchor : I)
    (row : I → ℝ) (col : P → ℝ) (x : I → P → ℝ) (hx : ∀ i p, 0 ≤ x i p)
    (hrow : ∀ i, ∑ p, x i p = row i) (hcol : ∀ p, ∑ i, x i p = col p)
    (hsupport : ∀ i p, x i p ≠ 0 → R (i, p)) : Nonempty (SparseTransport R row col) := by
  classical
  let old : {e // R e} → ℝ := fun e => x e.val.1 e.val.2
  let A := transportMargins R anchor
  obtain ⟨new, hn, heqn, hind⟩ := exists_nonnegative_solution_with_independent_columns A
    (A old) ⟨old, fun e => hx _ _, rfl⟩
  let y i p := extendColumns R new (i, p)
  have hold_pad (i : I) (p : P) : extendColumns R old (i, p) = x i p := by
    by_cases hr : R (i, p)
    · exact extendColumns_of_mem old hr
    · rw [extendColumns_of_not_mem old hr]
      exact (not_ne_iff.mp (mt (hsupport i p) hr)).symm
  have hnonneg (i : I) (p : P) : 0 ≤ y i p := by
    dsimp only [y]
    by_cases hr : R (i, p)
    · rw [extendColumns_of_mem new hr]
      exact hn _
    · rw [extendColumns_of_not_mem new hr]
  have hallowed (i : I) (p : P) (hp : y i p ≠ 0) : R (i, p) := by
    by_contra hr
    exact hp (extendColumns_of_not_mem new hr)
  have hcols (p : P) : ∑ i, y i p = col p := by
    have h := congr_fun heqn (.inr p)
    have hhNew := transportMargins_col R anchor new p
    have hhOld := transportMargins_col R anchor old p
    dsimp [A] at h
    rw [hhNew, hhOld] at h
    simpa only [hold_pad, hcol] using h
  have hotherRows (i : I) (hi : i ≠ anchor) : ∑ p, y i p = row i := by
    have h := congr_fun heqn (.inl ⟨i, hi⟩)
    have hhNew := transportMargins_row R anchor new ⟨i, hi⟩
    have hhOld := transportMargins_row R anchor old ⟨i, hi⟩
    dsimp [A] at h
    rw [hhNew, hhOld] at h
    simpa only [hold_pad, hrow] using h
  have hrows_eq : (∑ i, ∑ p, y i p) = ∑ i, row i := by
    rw [show (∑ i, row i) = ∑ i, ∑ p, x i p by simp only [hrow],
      Finset.sum_comm (f := fun i p => y i p), Finset.sum_comm (f := fun i p => x i p)]
    simp only [hcol, hcols]
  have hallrows (i : I) : ∑ p, y i p = row i := by
    by_cases hi : i = anchor
    · subst i
      rw [← Finset.sum_erase_add Finset.univ (fun i => ∑ p, y i p) (Finset.mem_univ anchor),
        ← Finset.sum_erase_add Finset.univ row (Finset.mem_univ anchor)] at hrows_eq
      have hsame : (∑ i ∈ Finset.univ.erase anchor, ∑ p, y i p) =
          ∑ i ∈ Finset.univ.erase anchor, row i :=
        Finset.sum_congr rfl fun i hi => hotherRows i (Finset.ne_of_mem_erase hi)
      rw [hsame] at hrows_eq
      exact add_left_cancel hrows_eq
    · exact hotherRows i hi
  refine ⟨{
    flow := y
    nonneg := hnonneg
    row_sum := hallrows
    col_sum := hcols
    allowed := hallowed
    support_bound := ?_
  }⟩
  have hdim := LinearMap.finrank_le_finrank_of_injective hind
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
    Fintype.card_subtype_compl (· = anchor), Fintype.card_subtype_eq] at hdim
  let supportEdge (e : {e : I × P // 0 < y e.1 e.2}) : {e // R e} :=
    ⟨e.val, hallowed _ _ e.property.ne'⟩
  have hk (e : {e : I × P // 0 < y e.1 e.2}) : 0 < new (supportEdge e) := by
    have he : extendColumns R new e.val = new (supportEdge e) :=
      extendColumns_of_mem new (supportEdge e).property
    exact he ▸ e.property
  let supportMap (e : {e : I × P // 0 < y e.1 e.2}) :
      {e : {e // R e} // 0 < new e} := ⟨supportEdge e, hk e⟩
  refine (Fintype.card_le_of_injective supportMap ?_).trans hdim
  intro u v he
  apply Subtype.ext
  exact congrArg (fun j => j.val.val) he

namespace SparseTransport
variable {R : I × P → Prop} {row : I → ℝ} {col : P → ℝ}

def users (F : SparseTransport R row col) (p : P) : Finset I :=
  Finset.univ.filter fun i => 0 < F.flow i p

def shared (F : SparseTransport R row col) : Finset P :=
  Finset.univ.filter fun p => 1 < (F.users p).card

theorem support_card_eq_sum_users (F : SparseTransport R row col) :
    Fintype.card {e : I × P // 0 < F.flow e.1 e.2} = ∑ p, (F.users p).card := by
  classical
  let equiv : {e : I × P // 0 < F.flow e.1 e.2} ≃
      Σ p : P, {i // 0 < F.flow i p} :=
    { toFun := fun e => ⟨e.val.2, e.val.1, e.property⟩
      invFun := fun e => ⟨(e.2.val, e.1), e.2.property⟩
      left_inv := fun e => by cases e; rfl
      right_inv := fun e => by cases e; rfl }
  rw [Fintype.card_congr equiv, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun p _ => Fintype.card_subtype _

/-- If every column has positive supply, at most `|I|-1` columns are
shared. -/
theorem shared_bound (F : SparseTransport R row col) (hpos : ∀ p, 0 < col p) :
    F.shared.card ≤ Fintype.card I - 1 := by
  classical
  have husers (p : P) : 0 < (F.users p).card := by
    by_contra h
    have hzero : F.users p = ∅ := Finset.card_eq_zero.mp (by omega)
    have heq (i : I) : F.flow i p = 0 := by
      apply le_antisymm _ (F.nonneg i p)
      by_contra hbad
      have hm : i ∈ F.users p := by simp [users, lt_of_not_ge hbad]
      rw [hzero] at hm
      exact (Finset.notMem_empty i) hm
    have hp := F.col_sum p
    simp [heq] at hp
    exact (hpos p).ne' hp.symm
  have hpt (p : P) : 1 + (if p ∈ F.shared then 1 else 0) ≤ (F.users p).card := by
    by_cases hp : p ∈ F.shared
    · have h := (Finset.mem_filter.mp hp).2
      simp [hp]
      omega
    · simp [hp]
      exact Finset.card_pos.mp (husers p)
  have h := Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset P)) => hpt p
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one] at h
  have hcard : (∑ p : P, if p ∈ F.shared then 1 else 0) = F.shared.card := by
    rw [← Finset.sum_filter]
    simp
  rw [hcard, ← F.support_card_eq_sum_users] at h
  have hsupport := F.support_bound
  omega

end SparseTransport
end
end Cake.Cubic.Market
