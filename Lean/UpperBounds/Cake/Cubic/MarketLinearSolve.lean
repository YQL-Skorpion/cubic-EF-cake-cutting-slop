import Cake.Cubic.MarketNonnegative
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Explicit candidates for a finite nonnegative real linear system.
For each fixed set of allowed columns, use Cramer's rule on the Gram
matrix. Some candidate passes whenever the system is feasible. -/

namespace Cake.Cubic.Market
open Matrix
open scoped BigOperators

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]

def gramSolve (A : Matrix Y X ℝ) (b : Y → ℝ) (i : X) : ℝ :=
  let G := Aᵀ * A
  Matrix.cramer G (Aᵀ *ᵥ b) i / G.det

theorem gramSolve_eq_of_injective (A : Matrix Y X ℝ) (b : Y → ℝ)
    (hinj : Function.Injective A.mulVec) {x : X → ℝ} (hsol : A *ᵥ x = b) :
    gramSolve A b = x := by
  let G := Aᵀ * A
  have hGinj : Function.Injective G.mulVec := by
    change Function.Injective G.mulVecLin
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self]
    exact LinearMap.ker_eq_bot.mpr hinj
  have hGdet : G.det ≠ 0 :=
    ((G.isUnit_iff_isUnit_det).mp (Matrix.mulVec_injective_iff_isUnit.mp hGinj)).ne_zero
  have hGb : G *ᵥ x = Aᵀ *ᵥ b := by rw [← Matrix.mulVec_mulVec, hsol]
  have hC : Matrix.cramer G (Aᵀ *ᵥ b) = G.det • x := by
    apply hGinj
    rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, hGb]
  funext i
  unfold gramSolve
  change Matrix.cramer G (Aᵀ *ᵥ b) i / G.det = x i
  rw [hC, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hGdet]

def restrictedMatrix (A : Matrix Y X ℝ) (S : Finset X) : Matrix Y S ℝ :=
  A.submatrix id Subtype.val

omit [Fintype Y] in
theorem restrictedMatrix_mulVec (A : Matrix Y X ℝ) (S : Finset X) (x : S → ℝ) :
    restrictedMatrix A S *ᵥ x = A *ᵥ extendColumns (· ∈ S) x := by
  classical
  funext i
  change (∑ j : S, restrictedMatrix A S i j * x j) =
    ∑ j, A i j * extendColumns (· ∈ S) x j
  let f j := A i j * extendColumns (· ∈ S) x j
  have huniv : (Finset.univ : Finset S) =
      (Finset.univ : Finset X).subtype (· ∈ S) := by ext j; simp
  calc
    (∑ j : S, restrictedMatrix A S i j * x j) = ∑ j : S, f j.val :=
      Finset.sum_congr rfl fun j _ => by simp [restrictedMatrix, f, extendColumns_of_mem x j.property]
    _ = ∑ j ∈ S, f j := by
      rw [huniv, Finset.sum_subtype_eq_sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = _ := Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
      simp [f, extendColumns_of_not_mem x hj]

def linearCandidate (A : Matrix Y X ℝ) (b : Y → ℝ) (S : Finset X) : X → ℝ :=
  extendColumns (· ∈ S) (gramSolve (restrictedMatrix A S) b)

theorem exists_linearCandidate_of_feasible (A : Matrix Y X ℝ) (b : Y → ℝ)
    (hfeasible : ∃ x, (∀ i, 0 ≤ x i) ∧ A *ᵥ x = b) :
    ∃ S : Finset X, (∀ i, 0 ≤ linearCandidate A b S i) ∧ A *ᵥ linearCandidate A b S = b := by
  obtain ⟨x, hx, hAx, hinj⟩ := exists_nonnegative_solution_with_independent_columns A.mulVecLin b
    hfeasible
  let S := positiveColumns x
  let x' (j : S) := x j.val
  have extend_eq : extendColumns (· ∈ S) x' = x := by
    funext i
    by_cases hi : i ∈ S
    · exact extendColumns_of_mem x' hi
    · rw [extendColumns_of_not_mem x' hi]
      exact (le_antisymm (le_of_not_gt (fun h => hi ((mem_positiveColumns x i).mpr h))) (hx i)).symm
  have hSol : restrictedMatrix A S *ᵥ x' = b := by
    rw [restrictedMatrix_mulVec, extend_eq]
    exact hAx
  have hInject : Function.Injective (restrictedMatrix A S).mulVec := by
    intro u v huv
    rw [restrictedMatrix_mulVec, restrictedMatrix_mulVec] at huv
    let e : S ≃ {i // 0 < x i} := Equiv.subtypeEquivRight (mem_positiveColumns x)
    have hpad (z : S → ℝ) :
        extendColumns (· ∈ S) z = extendColumns (fun i => 0 < x i) (z ∘ e.symm) := by
      ext j
      by_cases hj : j ∈ S
      · have hp := (mem_positiveColumns x j).mp hj
        rw [extendColumns_of_mem z hj,
          extendColumns_of_mem (P := fun i => 0 < x i) (z ∘ e.symm) hp]
        rfl
      · have hp : ¬ 0 < x j := fun h => hj ((mem_positiveColumns x j).mpr h)
        rw [extendColumns_of_not_mem z hj,
          extendColumns_of_not_mem (P := fun i => 0 < x i) (z ∘ e.symm) hp]
    rw [hpad u, hpad v] at huv
    have h := hinj (show A.mulVecLin (extendColumns (fun i => 0 < x i) (u ∘ e.symm)) =
        A.mulVecLin (extendColumns (fun i => 0 < x i) (v ∘ e.symm)) from huv)
    funext j
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congr_fun h (e j)
  have heq : linearCandidate A b S = x := by
    rw [linearCandidate, gramSolve_eq_of_injective _ _ hInject hSol, extend_eq]
  exact ⟨S, by rwa [heq], by rwa [heq]⟩

section Measurable
variable {Ω : Type*} [MeasurableSpace Ω]

private theorem measurable_det_entries (A : Ω → Matrix X X ℝ)
    (hA : ∀ i j, Measurable (fun ω => A ω i j)) :
    Measurable (fun ω => (A ω).det) := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact Finset.measurable_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod _ fun i _ => hA (σ i) i)

theorem measurable_gramSolve (A : Ω → Matrix Y X ℝ) (b : Ω → Y → ℝ)
    (hA : ∀ i j, Measurable (fun ω => A ω i j)) (hb : ∀ i, Measurable (fun ω => b ω i))
    (j : X) : Measurable (fun ω => gramSolve (A ω) (b ω) j) := by
  let G ω := (A ω)ᵀ * A ω
  let c ω := (A ω)ᵀ *ᵥ b ω
  have hG (i j : X) : Measurable (fun ω => G ω i j) := by
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun k _ => (hA k i).mul (hA k j)
  have hc (i : X) : Measurable (fun ω => c ω i) := by
    simp only [c, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun k _ => (hA k i).mul (hb k)
  have hUpdate i k : Measurable (fun ω => ((G ω).updateCol j (c ω)) i k) := by
    by_cases hjk : k = j
    · simpa [Matrix.updateCol_apply, hjk] using hc i
    · simpa [Matrix.updateCol_apply, hjk] using hG i k
  change Measurable (fun ω => Matrix.cramer (G ω) (c ω) j / (G ω).det)
  simp only [Matrix.cramer_apply]
  exact (measurable_det_entries _ hUpdate).div (measurable_det_entries G hG)

omit [Fintype X] in
theorem measurable_linearCandidate (A : Ω → Matrix Y X ℝ) (b : Ω → Y → ℝ)
    (hA : ∀ i j, Measurable (fun ω => A ω i j)) (hb : ∀ i, Measurable (fun ω => b ω i))
    (S : Finset X) (i : X) :
    Measurable (fun ω => linearCandidate (A ω) (b ω) S i) := by
  by_cases hi : i ∈ S
  · have h := measurable_gramSolve (fun ω => restrictedMatrix (A ω) S) b
      (fun j k => hA j k.val) hb (⟨i, hi⟩ : S)
    simpa only [linearCandidate, extendColumns_of_mem _ hi] using h
  · simp only [linearCandidate, extendColumns_of_not_mem _ hi, measurable_const]

end Measurable

end
end Cake.Cubic.Market
