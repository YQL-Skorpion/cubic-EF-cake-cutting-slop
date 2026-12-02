import Cake.Cubic.CertificateArcs

/-! # An ordinary-query implementation of the equal-reference histogram

The last parent is the entire uncut tail. This retains any cake of zero
reference value even if other rows value that material. -/
namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical
noncomputable section

variable {n : ℕ}

/-- With `cuts` fresh boundaries, return `cuts + 1` parents. -/
def cutReferenceParents (ref : Fin n) (width : ℝ) : ℕ → List (Cell n) →
    Dialogue (Fin n) (List (List (Cell n)))
  | 0, C => .ret [C]
  | cuts + 1, C =>
    (split ref width C).bind fun halves =>
      (cutReferenceParents ref width cuts halves.2).bind fun tail => .ret (halves.1 :: tail)

structure ReferenceParentsSpec (v : Fin n → Valuation) (ref : Fin n)
    (width : ℝ) (count : ℕ) (source : List (Cell n)) (out : List (List (Cell n))) : Prop where
  count_correct : out.length = count
  checked : ∀ c ∈ out, Sound v c ∧ total ref c = width
  preserves : ∀ (A : Type) [AddCommMonoid A] (w : Content A), w.cells out.flatten = w.cells source

/-- The histogram charges one Cut and at most one Eval in each row per
fresh reference boundary. The input chart may have any number of cached
components. -/
theorem cutReferenceParents_checked (v : Fin n → Valuation) (ref : Fin n) (width : ℝ)
    (cuts : ℕ) (C : List (Cell n)) (sound : Sound v C) (widthNonneg : 0 ≤ width)
    (full : total ref C = (cuts + 1 : ℕ) * width) :
    Dialogue.Checked v (ReferenceParentsSpec v ref width (cuts + 1) C)
      (cuts * (n + 1)) (cutReferenceParents ref width cuts C) := by
  induction cuts generalizing C with
  | zero =>
    apply Dialogue.Checked.ret
    refine ⟨rfl, fun t ht => ?_, fun A _ obs => ?_⟩
    · obtain rfl := List.mem_singleton.mp ht
      exact ⟨sound, by simpa using full⟩
    · simp
  | succ cuts ih =>
    have fits : width ≤ total ref C := by
      rw [full]
      have hn : (1 : ℝ) ≤ (cuts + 1 + 1 : ℕ) := by exact_mod_cast (show 1 ≤ cuts + 1 + 1 by omega)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hn widthNonneg
    simp only [cutReferenceParents, Nat.succ_mul, Nat.add_comm (cuts * (n + 1))]
    apply (split_checked v ref width C sound widthNonneg fits).bind (n := cuts * (n + 1))
    rintro ⟨L, R⟩ first
    have rest : total ref R = (cuts + 1 : ℕ) * width := by
      have paid := first.2.2.2.1
      have sum := first.2.2.2.2 ref
      simp only at paid sum
      push_cast at full ⊢
      linarith
    have tail := ih R first.2.1 rest
    simpa using tail.bind (n := 0)
      (p' := ReferenceParentsSpec v ref width (cuts + 1 + 1) C)
      (fun out => .ret (L :: out)) (fun out right => .ret (by
        refine ⟨by simp [right.count_correct], fun p hp => ?_, fun A _ obs => ?_⟩
        · rcases List.mem_cons.mp hp with rfl | other
          · exact ⟨first.1, first.2.2.2.1⟩
          · exact right.checked p other
        · change obs.cells (L ++ out.flatten) = obs.cells C
          rw [Content.cells_append, right.preserves A obs]
          exact first.2.2.1.conserves obs))

/-- Set the parent width from the total in the reference row. -/
theorem normalizedReferenceParents_checked (v : Fin n → Valuation) (ref : Fin n)
    (q : ℕ) (qpos : 0 < q) (C : List (Cell n)) (sound : Sound v C)
    (massNonneg : 0 ≤ total ref C) :
    let width := total ref C / q
    Dialogue.Checked v (ReferenceParentsSpec v ref width q C)
      ((q - 1) * (n + 1)) (cutReferenceParents ref width (q - 1) C) := by
  let width := total ref C / q
  have qeq : q - 1 + 1 = q := by omega
  have full : total ref C = (q - 1 + 1 : ℕ) * width := by
    rw [qeq]
    dsimp [width]
    rw [mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr qpos.ne')]
  have hw : 0 ≤ width := div_nonneg massNonneg (Nat.cast_nonneg _)
  simpa only [qeq] using cutReferenceParents_checked v ref width (q - 1) C sound hw full

end
end Cake.Cubic
