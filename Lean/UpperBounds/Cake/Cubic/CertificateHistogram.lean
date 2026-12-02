import Cake.Cubic.CertificateResidue
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Quantitative bounds from the passing histogram

Every irregular parent contributes a definite amount to the total observed
absolute discrepancy. Rows with large parent masses can therefore be
refined with a total number of interior marks linear in the number of
parents. -/
namespace Cake.Cubic

open scoped BigOperators Classical
noncomputable section

variable {I P : Type*} [Fintype I] [Fintype P]

def irregularParents (v : I → P → ℝ) (unit : ℝ) : Finset P :=
  Finset.univ.filter fun p => ∃ i, v i p < unit / 2 ∨ 2 * unit < v i p

theorem irregularParent_mem {v : I → P → ℝ} {unit : ℝ} {p : P} :
    p ∈ irregularParents v unit ↔ ∃ i, v i p < unit / 2 ∨ 2 * unit < v i p := by
  simp [irregularParents]

theorem regularParent_rows {v : I → P → ℝ} {unit : ℝ} {p : P}
    (h : p ∉ irregularParents v unit) (i : I) :
    unit / 2 ≤ v i p ∧ v i p ≤ 2 * unit := by
  exact ⟨le_of_not_gt (fun e => h (irregularParent_mem.mpr ⟨i, .inl e⟩)),
    le_of_not_gt (fun e => h (irregularParent_mem.mpr ⟨i, .inr e⟩))⟩

theorem histogram_total_deviation (v : I → P → ℝ) (unit β : ℝ)
    (hk : 0 < Fintype.card I)
    (passes : ∀ i, (∑ p, |v i p - unit|) / 2 ≤ β / (Fintype.card I : ℝ)) :
    (∑ p, ∑ i, |v i p - unit|) ≤ 2 * β := by
  have hk0 : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [Finset.sum_comm]
  calc
    (∑ i, ∑ p, |v i p - unit|) ≤ ∑ _i : I, (2 * (β / (Fintype.card I : ℝ))) :=
      Finset.sum_le_sum fun i _ => by linarith [passes i]
    _ = 2 * β := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp

/-- Under the histogram test, at most `4βq` parents are irregular and
their union is worth at most `5β` to each agent. -/
theorem irregular_histogram_bounds (v : I → P → ℝ) (β : ℝ)
    (hk : 2 ≤ Fintype.card I) (hq : 0 < Fintype.card P)
    (passes : ∀ i, (∑ p, |v i p - 1 / (Fintype.card P : ℝ)|) / 2 ≤
      β / (Fintype.card I : ℝ)) :
    let unit := 1 / (Fintype.card P : ℝ)
    let bad := irregularParents v unit
    (bad.card : ℝ) ≤ 4 * β * (Fintype.card P : ℝ) ∧
    ∀ i, (∑ p ∈ bad, v i p) ≤ 5 * β := by
  let unit : ℝ := 1 / (Fintype.card P : ℝ)
  let bad := irregularParents v unit
  have qpos : 0 < (Fintype.card P : ℝ) := Nat.cast_pos.mpr hq
  have upos : 0 < unit := one_div_pos.mpr qpos
  have k2 : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast hk
  have kpos : 0 < (Fintype.card I : ℝ) := by linarith
  have total := histogram_total_deviation v unit β (show 0 < Fintype.card I by omega) passes
  have detection (p : P) (hp : p ∈ bad) : unit / 2 ≤ ∑ i, |v i p - unit| := by
    obtain ⟨i, h⟩ := irregularParent_mem.mp hp
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => abs_nonneg (v i p - unit)) (Finset.mem_univ i))
    rcases h with small | large
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_pos (by linarith)]
      linarith
  have scaledCount : (bad.card : ℝ) * (unit / 2) ≤ 2 * β := by
    calc
      (bad.card : ℝ) * (unit / 2) = ∑ _p ∈ bad, unit / 2 := by simp
      _ ≤ ∑ p ∈ bad, ∑ i, |v i p - unit| := Finset.sum_le_sum detection
      _ ≤ ∑ p, ∑ i, |v i p - unit| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ =>
          Finset.sum_nonneg fun i _ => abs_nonneg (v i p - unit)
      _ ≤ 2 * β := total
  have count : (bad.card : ℝ) ≤ 4 * β * (Fintype.card P : ℝ) := by
    have factor : unit / 2 = 1 / (2 * (Fintype.card P : ℝ)) := by dsimp [unit]; field_simp
    rw [factor, mul_one_div] at scaledCount
    have h := (div_le_iff₀ (show 0 < 2 * (Fintype.card P : ℝ) by positivity)).mp scaledCount
    linarith
  refine ⟨count, fun i => ?_⟩
  have error : (∑ p, |v i p - unit|) ≤ β := by
    have h := mul_le_mul_of_nonneg_right
      (show (∑ p, |v i p - unit|) / 2 ≤ β / (Fintype.card I : ℝ) from passes i) kpos.le
    rw [div_mul_cancel₀ _ kpos.ne'] at h
    have hsum : 0 ≤ ∑ p, |v i p - unit| := Finset.sum_nonneg fun p _ => abs_nonneg _
    have halfNonneg : 0 ≤ (∑ p, |v i p - unit|) / 2 := div_nonneg hsum (by norm_num)
    have larger := mul_le_mul_of_nonneg_left k2 halfNonneg
    linarith
  calc
    (∑ p ∈ bad, v i p) ≤ ∑ p ∈ bad, (unit + |v i p - unit|) :=
      Finset.sum_le_sum fun p _ => by linarith [le_abs_self (v i p - unit)]
    _ = (bad.card : ℝ) * unit + ∑ p ∈ bad, |v i p - unit| := by simp [Finset.sum_add_distrib]
    _ ≤ (bad.card : ℝ) * unit + β :=
      add_le_add le_rfl ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun p _ _ => abs_nonneg (v i p - unit)).trans error)
    _ ≤ 5 * β := by linarith

/-- Every mark is placed in a row whose mass exceeds twice the reference
unit, so twice the absolute deviation finances all such marks. -/
theorem irregular_histogram_mark_count (v : I → P → ℝ) (unit β : ℝ) (marks : I → P → ℕ)
    (unitPos : 0 < unit) (kpos : 0 < Fintype.card I)
    (passes : ∀ i, (∑ p, |v i p - unit|) / 2 ≤ β / (Fintype.card I : ℝ))
    (largeOnly : ∀ i p, 0 < marks i p → 2 * unit < v i p)
    (markSpace : ∀ i p, (marks i p : ℝ) * unit ≤ v i p) :
    ((∑ i, ∑ p, marks i p : ℕ) : ℝ) ≤ 4 * β / unit := by
  have total := histogram_total_deviation v unit β kpos passes
  have each (i : I) (p : P) : (marks i p : ℝ) * unit ≤ 2 * |v i p - unit| := by
    by_cases hm : 0 < marks i p
    · have h := largeOnly i p hm
      rw [abs_of_pos (by linarith)]
      linarith [markSpace i p]
    · have h : marks i p = 0 := by omega
      rw [h, Nat.cast_zero, zero_mul]
      positivity
  apply (le_div_iff₀ unitPos).mpr
  simp only [Nat.cast_sum, Finset.sum_mul]
  calc
    (∑ i, ∑ p, (marks i p : ℝ) * unit) ≤ ∑ i, ∑ p, 2 * |v i p - unit| :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ => each i p
    _ = 2 * ∑ p, ∑ i, |v i p - unit| := by rw [Finset.sum_comm]; simp [Finset.mul_sum]
    _ ≤ 4 * β := by linarith

end
end Cake.Cubic
