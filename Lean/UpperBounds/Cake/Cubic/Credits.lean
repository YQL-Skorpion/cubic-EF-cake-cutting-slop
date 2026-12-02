import Cake.NearCubic.Matching

/-! The credits for reassigning the already allocated pieces in Lemma 3. -/

namespace Cake.Cubic.Credits

open Cake.NearCubic.Matching Finset
open scoped BigOperators Classical

variable {I : Type*}

/-- The value of each alternative bundle plus its owner's credit is at most
the observer's value for their own bundle plus their own credit. -/
def EnvyFreeWith (a : I → I → ℝ) (p : I → ℝ) : Prop :=
  ∀ i j, a i j + p j ≤ a i i + p i

private theorem weight_le_sum_charges (w : I → I → ℝ) (d : I → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hw : ∀ i j, w i j ≤ d i) (x : I) (ys : List I)
    (hnd : (x :: ys).Nodup) :
    weight w x ys ≤ ∑ i ∈ (x :: ys).toFinset, d i := by
  classical
  induction ys generalizing x with
  | nil => simpa [weight] using hd x
  | cons y ys ih =>
    have hx : x ∉ (y :: ys).toFinset := by
      simpa only [List.mem_toFinset] using (List.nodup_cons.mp hnd).1
    rw [List.toFinset_cons, Finset.sum_insert hx]
    simpa only [weight] using add_le_add (hw x y) (ih y hnd.of_cons)

/-- Lemma 3. A whole-bundle reassignment repairs a row defect of at most `t`
with nonnegative credits capped by `k * t`, where `k` is the number of buyers. -/
theorem repair_credits [Fintype I] (a : I → I → ℝ) {t : ℝ}
    (defect : ∀ i j, a i j - a i i ≤ t) :
    ∃ M : Equiv.Perm I, ∃ p : I → ℝ,
      (∀ i, 0 ≤ p i ∧ p i ≤ (Fintype.card I : ℝ) * t) ∧
      EnvyFreeWith (fun i j => a i (M j)) p := by
  classical
  let G : I → I → Prop := fun _ _ => True
  obtain ⟨M, hM⟩ := optimal_exists G a (B := Equiv.refl I) (fun _ => trivial)
  let w (i j : I) := a i (M j) - a i (M i)
  let d (i : I) := a i i + t - a i (M i)
  have hd (i : I) : 0 ≤ d i := by
    dsimp [d]
    linarith [defect i (M i)]
  have hw (i j : I) : w i j ≤ d i := by
    dsimp [w, d]
    linarith [defect i (M j)]
  have hsum : ∑ i, d i ≤ (Fintype.card I : ℝ) * t := by
    have hid := hM.2 (Equiv.refl I) (fun _ => trivial)
    simp only [welfare, Equiv.refl_apply] at hid
    simp only [d, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ]
    linarith
  have hopt (P : Equiv.Perm I) : ∑ i, w i (P i) ≤ 0 := by
    have h := hM.2 (P.trans M) (fun _ => trivial)
    simpa only [w, Finset.sum_sub_distrib, welfare, Equiv.trans_apply, sub_nonpos] using h
  obtain ⟨p, hp, he, hcap, _⟩ := least_credits_of_path_bound G w (fun _ => trivial)
    (by simp [w]) (fun P _ => hopt P) (B := (Fintype.card I : ℝ) * t) (by
      intro x ys hnd _
      exact (weight_le_sum_charges w d hd hw x ys hnd).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => hd i)).trans hsum))
  refine ⟨M, p, fun i => ⟨hp i, hcap i⟩, ?_⟩
  intro i j
  have h := he i j trivial
  dsimp [w] at h
  linarith

/-- An already envy-free assignment supports the zero credits and is kept. -/
theorem keep_envy_free (a : I → I → ℝ) (h : ∀ i j, a i j ≤ a i i) :
    EnvyFreeWith a (fun _ => 0) := by
  simpa [EnvyFreeWith] using h

end Cake.Cubic.Credits
