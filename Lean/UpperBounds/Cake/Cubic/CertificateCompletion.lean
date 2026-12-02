import Cake.Cubic.CertificatePayments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Completion and buffer repair

This implements the physical correctness argument at the end of the
paper. A common subdivision records irrevocable pieces and the child bank.
The child is supplied only with tiles of that bank and returns labels from
the selected side. -/
namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Spatial
noncomputable section

variable {I T : Type*}

/-- The labels supplied by the child can refer only to still-free tiles,
and must belong to the selected side. -/
def appendChild (old : T → Option I) (inside : I → Prop)
    (child : {t : T // old t = none} → {i : I // inside i}) (t : T) : I :=
  if h : old t = none then (child ⟨t, h⟩).val
  else (old t).get (Option.isSome_iff_ne_none.mpr h)

def childGrant (old : T → Option I) (inside : I → Prop)
    (child : {t : T // old t = none} → {i : I // inside i}) (j : I) (t : T) : Prop :=
  ∃ h : old t = none, (child ⟨t,h⟩).val = j

theorem appendChild_eq {old : T → Option I} {inside : I → Prop}
    (child : {t : T // old t = none} → {i : I // inside i}) (j : I) (t : T) :
    appendChild old inside child t = j ↔ old t = some j ∨ childGrant old inside child j t := by
  cases h : old t <;> simp [appendChild, childGrant, h]

theorem mesh_value_false {a b : ℝ} (m : Mesh T a b) (v : Valuation) :
    m.value v (fun _ => False) = 0 := by
  induction m with
  | nil => rfl
  | tile _ _ _ ih => simp [Mesh.value, ih]

theorem mesh_value_nonneg {a b : ℝ} (m : Mesh T a b) (v : Valuation) (p : T → Prop) :
    0 ≤ m.value v p := by
  rw [← mesh_value_false m v]
  exact m.value_mono v (fun _ h => h.elim)

/-- A correct child allocation completes the actual cake. The old allocation
is envy-free, and the outside-to-inside old margins pay for the entire
child bank. There is no assumption on the valuations of outsiders within
the child bank beyond this upper bound. -/
theorem complete_of_protected_residue (m : Mesh T 0 1) (v : I → Valuation)
    (old : T → Option I) (inside : I → Prop)
    (child : {t : T // old t = none} → {i : I // inside i}) (scale : I → ℝ) (d : ℝ)
    (positive : ∀ i, 0 < scale i)
    (oldEF : ∀ i j, m.value (v i) (fun t => old t = some j) ≤
      m.value (v i) (fun t => old t = some i))
    (margin : ∀ i j, ¬inside i → inside j →
      d ≤ scale i * (m.value (v i) (fun t => old t = some i) -
        m.value (v i) (fun t => old t = some j)))
    (small : ∀ i, ¬inside i → scale i * m.value (v i) (fun t => old t = none) ≤ d)
    (childEF : ∀ i j, inside i → inside j →
      m.value (v i) (childGrant old inside child j) ≤
        m.value (v i) (childGrant old inside child i)) :
    let X := (render m (appendChild old inside child)).2.pieces
    Cake.Complete X ∧ IsEnvyFree v X := by
  classical
  let final := appendChild old inside child
  let x (i j : I) := m.value (v i) (fun t => old t = some j)
  let y (i j : I) := m.value (v i) (childGrant old inside child j)
  have values (i j : I) : m.value (v i) (fun t => final t = j) = x i j + y i j := by
    have eq : (fun t => final t = j) =
        (fun t => old t = some j ∨ childGrant old inside child j t) :=
      funext fun t => propext (appendChild_eq child j t)
    rw [eq, mesh_value_or m (v i)]
    intro t h
    obtain ⟨sold, hbank, _⟩ := h
    rw [sold] at hbank
    contradiction
  have zero (i j : I) (hj : ¬inside j) : y i j = 0 := by
    have eq : childGrant old inside child j = fun _ => False := by
      funext t
      apply propext
      refine ⟨?_, False.elim⟩
      rintro ⟨h, heq⟩
      exact hj (heq ▸ (child ⟨t,h⟩).property)
    dsimp only [y]
    rw [eq, mesh_value_false]
  have gainBound (i j : I) : y i j ≤ m.value (v i) (fun t => old t = none) :=
    m.value_mono (v i) (fun _ h => h.choose)
  have nonneg (i j : I) : 0 ≤ y i j := mesh_value_nonneg m (v i) _
  dsimp only
  refine ⟨Runs.complete _, ?_⟩
  intro i j
  rw [render_value, render_value, values, values]
  have comparison : x i j ≤ x i i := oldEF i j
  by_cases hi : inside i <;> by_cases hj : inside j
  · exact add_le_add comparison (childEF i j hi hj)
  · rw [zero i j hj]
    linarith [nonneg i i]
  · rw [zero i i hi]
    have scaledGain := mul_le_mul_of_nonneg_left (gainBound i j) (positive i).le
    have enough : y i j ≤ x i i - x i j :=
      le_of_mul_le_mul_left (scaledGain.trans ((small i hi).trans (margin i j hi hj))) (positive i)
    linarith
  · rw [zero i j hj, zero i i hi]
    exact add_le_add comparison le_rfl

/-- A certified near-equal reserve gives repairable old labels when the
buffer is chosen as in the small-margin branch of Lemma 9. -/
theorem small_buffer_defect {ε τ γ value defect : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (τ1 : τ ≤ 1)
    (size : γ = 4 * ε / τ)
    (buffer : |value - γ| ≤ ε) (different : defect ≤ 2 * ε) :
    0 < value ∧ defect / value ≤ τ ∧ value ≤ 5 * ε / τ := by
  have hγ : τ * γ = 4 * ε := by
    rw [size]
    field_simp
  have hτε : τ * ε ≤ ε := by
    simpa using mul_le_mul_of_nonneg_right τ1 hε.le
  have hγε : 0 < γ - ε := by
    apply pos_of_mul_pos_right (a := τ) _ hτ.le
    rw [mul_sub, hγ]
    linarith
  obtain ⟨lo, up⟩ := abs_le.mp buffer
  have positive : 0 < value := by linarith
  refine ⟨positive, (div_le_iff₀ positive).mpr ?_, ?_⟩
  · have e := mul_le_mul_of_nonneg_left (show γ - ε ≤ value by linarith) hτ.le
    rw [mul_sub, hγ] at e
    linarith
  · apply (le_div_iff₀ hτ).mpr
    have e := mul_le_mul_of_nonneg_left (show value ≤ γ + ε by linarith) hτ.le
    rw [mul_add, hγ] at e
    nlinarith

/-- Error from a reference-equal allocation bounds the raw envy defect by
twice the reference discrepancy, measured in the same normalized row. -/
theorem approximate_equal_defect {a b target ε : ℝ}
    (own : |a - target| ≤ ε) (rival : |b - target| ≤ ε) :
    b - a ≤ 2 * ε :=
  by linarith [(abs_le.mp own).1, (abs_le.mp rival).2]

end
end Cake.Cubic
