import Cake.Cubic.Credits
import Cake.Cubic.TrainMenusSelectionPaths
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.PiLex

/-! Lemma 2. A sequence of maximum round matchings keeps all supporting
credits below the value of a single item, independently of the number of items. -/

namespace Cake.Cubic.Credits

open Cake.NearCubic.Matching Finset
open scoped BigOperators Classical

variable {I J : Type*}

private noncomputable def atRound {R : Type*} (t : R) (p : Equiv.Perm I) : Equiv.Perm (R × I) where
  toFun x := if x.1 = t then (x.1, p x.2) else x
  invFun x := if x.1 = t then (x.1, p.symm x.2) else x
  left_inv := by rintro ⟨s, i⟩; by_cases hs : s = t <;> simp [hs]
  right_inv := by rintro ⟨s, i⟩; by_cases hs : s = t <;> simp [hs]

private theorem atRound_same {R : Type*} (t : R) (p : Equiv.Perm I) (i : I) :
    atRound t p (t, i) = (t, p i) := by
  change (if t = t then (t, p i) else (t, i)) = _
  simp

private theorem atRound_other {R : Type*} {s t : R} (hst : s ≠ t) (p : Equiv.Perm I) (i : I) :
    atRound t p (s, i) = (s, i) := by
  change (if s = t then (s, p i) else (s, i)) = _
  simp [hst]

private theorem weight_sum {R : Type*} [Fintype R] (w : R → I → I → ℝ) (x : I) (ys : List I) :
    weight (fun i j => ∑ t, w t i j) x ys = ∑ t, weight (w t) x ys := by
  induction ys generalizing x with
  | nil => simp [weight]
  | cons y ys ih => simp [weight, ih, Finset.sum_add_distrib]

private theorem telescoping_bound {r : ℕ} (w a : Fin (r + 1) → ℝ)
    (step : ∀ t : Fin r, w t.castSucc + a t.succ ≤ a t.castSucc)
    (last : w (Fin.last r) ≤ a (Fin.last r)) : ∑ t, w t ≤ a 0 := by
  induction r with
  | zero => simpa using last
  | succ r ih =>
    rw [Fin.sum_univ_succ]
    have htail := ih (fun t => w t.succ) (fun t => a t.succ)
      (fun t => step t.succ) last
    have hfirst := step 0
    change (∑ i : Fin (r + 1), w i.succ) ≤ a (0 : Fin (r + 1)).succ at htail
    change w (0 : Fin (r + 2)) + a (0 : Fin (r + 1)).succ ≤ a (0 : Fin (r + 2)) at hfirst
    linarith

/-- The ordinary welfare of each round, in chronological order. -/
noncomputable def paddedObjective [Fintype I] {r : ℕ}
    (v : I → (Fin (r + 1) × I) → ℝ) (A : Equiv.Perm (Fin (r + 1) × I)) (t : Fin (r + 1)) : ℝ :=
  ∑ i, v i (A (t, i))

/-- The gain from switching entire allocated bundles after all the rounds. -/
noncomputable def paddedDeviation {r : ℕ}
    (v : I → (Fin (r + 1) × I) → ℝ) (A : Equiv.Perm (Fin (r + 1) × I)) (i j : I) : ℝ :=
  ∑ t : Fin (r + 1), (v i (A (t, j)) - v i (A (t, i)))

/-- Any lexicographically maximum round schedule supports the bounded credits
computed by the finite maximum over simple paths. -/
theorem padded_credits_of_optimum [Fintype I] {r : ℕ} (v : I → (Fin (r + 1) × I) → ℝ) {b : ℝ}
    (bounds : ∀ i j, 0 ≤ v i j ∧ v i j ≤ b) (A : Equiv.Perm (Fin (r + 1) × I))
    (optimal : ∀ P, toLex (paddedObjective v P) ≤ toLex (paddedObjective v A)) :
    (∀ i, 0 ≤ finitePathCredit (paddedDeviation v A) i ∧ finitePathCredit (paddedDeviation v A) i ≤ b) ∧
      EnvyFreeWith (fun i j => ∑ t, v i (A (t, j))) (finitePathCredit (paddedDeviation v A)) := by
  classical
  let R := Fin (r + 1)
  let gain (t : R) (i j : I) := v i (A (t, j)) - v i (A (t, i))
  let depot (i j : I) := ∑ t : R, gain t i j
  let Allowed : I → I → Prop := fun _ _ => True
  have change_le (t : R) (P : Equiv.Perm (R × I))
      (same : ∀ s < t, ∀ i, P (s, i) = (s, i)) :
      (∑ i, v i (A (P (t, i)))) ≤ ∑ i, v i (A (t, i)) := by
    have best := optimal (P.trans A)
    apply Pi.apply_le_of_toLex best
    intro s hs
    exact Finset.sum_congr rfl (fun i _ => by simp [same s hs i])
  have cycle_round (t : R) (P : Equiv.Perm I) : (∑ i, gain t i (P i)) ≤ 0 := by
    have he := change_le t (atRound t P) (fun s hs i => atRound_other hs.ne _ _)
    simpa [atRound_same, gain, Finset.sum_sub_distrib] using he
  have cycle_all (P : Equiv.Perm I) : ∑ i, depot i (P i) ≤ 0 := by
    dsimp [depot]
    rw [Finset.sum_comm]
    exact Finset.sum_nonpos fun t _ => cycle_round t P
  have path_bound (x : I) (ys : List I) (hnd : (x :: ys).Nodup) : weight depot x ys ≤ b := by
    let z := (x :: ys).getLast (by simp)
    let P := (x :: ys).formPerm
    have Pz : P z = x := List.formPerm_apply_getLast _ _
    have path_eq (t : R) :
        weight (gain t) x ys + (v z (A (t, x)) - v z (A (t, z))) = ∑ i, gain t i (P i) :=
      weight_close_eq_perm (gain t) (by simp [gain]) x ys hnd
    have last : weight (gain (Fin.last r)) x ys ≤ v z (A (Fin.last r, z)) := by
      linarith [path_eq (Fin.last r), cycle_round (Fin.last r) P, (bounds z (A (Fin.last r, x))).1]
    have step (t : Fin r) :
        weight (gain t.castSucc) x ys + v z (A (t.succ, z)) ≤ v z (A (t.castSucc, z)) := by
      let Q := (atRound t.castSucc P).trans (Equiv.swap (t.castSucc, x) (t.succ, z))
      have ht : t.castSucc ≠ t.succ := by
        intro he; have := congrArg Fin.val he; simp at this
      have hst (s : R) (hs : s < t.castSucc) : s ≠ t.succ := by
        have hh : t.castSucc < t.succ := by exact Nat.lt_succ_self _
        exact (hs.trans hh).ne
      have hcomp := change_le t.castSucc Q (by
        intro s hs i
        have h1 : (s, i) ≠ (t.castSucc, x) := fun he => hs.ne (congrArg Prod.fst he)
        have h2 : (s, i) ≠ (t.succ, z) := fun he => hst s hs (congrArg Prod.fst he)
        simp [Q, atRound_other hs.ne, Equiv.swap_apply_of_ne_of_ne h1 h2])
      have delta : (∑ i, v i (A (Q (t.castSucc, i)))) =
          (∑ i, v i (A (t.castSucc, P i))) + (v z (A (t.succ, z)) - v z (A (t.castSucc, x))) := by
        calc
          _ = ∑ i, (v i (A (t.castSucc, P i)) +
              (if i = z then v z (A (t.succ, z)) - v z (A (t.castSucc, x)) else 0)) := by
            apply Finset.sum_congr rfl
            intro i _
            by_cases hi : i = z
            · subst i
              simp [Q, atRound_same, Pz]
            · have h1 : (t.castSucc, P i) ≠ (t.castSucc, x) := by
                intro he
                exact hi (P.injective ((congrArg Prod.snd he).trans Pz.symm))
              have h2 : (t.castSucc, P i) ≠ (t.succ, z) := fun he => ht (congrArg Prod.fst he)
              simp [Q, atRound_same, Equiv.swap_apply_of_ne_of_ne h1 h2, hi]
          _ = _ := by simp [Finset.sum_add_distrib]
      rw [delta] at hcomp
      have he := path_eq t.castSucc
      simp only [gain, Finset.sum_sub_distrib] at he
      linarith
    rw [weight_sum]
    exact (telescoping_bound (fun t => weight (gain t) x ys) (fun t => v z (A (t, z))) step last).trans
      (bounds z (A (0, z))).2
  obtain ⟨hp, hpref, hcap, _⟩ := simplePathCredit_spec Allowed depot (fun _ => trivial)
    (by simp [depot, gain]) (fun P _ => cycle_all P) (fun x ys hnd _ => path_bound x ys hnd)
  have eq (i : I) : finitePathCredit (paddedDeviation v A) i = simplePathCredit Allowed depot i :=
    finitePathCredit_eq_simplePathCredit _ _
  refine ⟨fun i => by rw [eq]; exact ⟨hp i, hcap i⟩, ?_⟩
  intro i j
  rw [eq, eq]
  have h := hpref i j trivial
  change (∑ t : R, gain t i j) + _ ≤ _ at h
  have value_eq : (∑ t : R, gain t i j) = (∑ t : R, v i (A (t, j))) - ∑ t : R, v i (A (t, i)) :=
    Finset.sum_sub_distrib _ _
  rw [value_eq] at h
  dsimp only
  linarith

/-- The recorded value of the bundle assigned to `j` in observer `i`'s row. -/
noncomputable def itemBundleValue [Fintype J] (v : I → J → ℝ) (assign : J → I) (i j : I) : ℝ :=
  ∑ x, if assign x = j then v i x else 0

/-- The named slot of each real item in the dummy-padded instance. -/
noncomputable def smallItemPad [Fintype J] (i₀ : I) (x : J) : Fin (Fintype.card J + 1) × I :=
  ((Fintype.equivFin J x).castSucc, i₀)

noncomputable def smallItemPaddedValue [Fintype J] (i₀ : I) (v : I → J → ℝ)
    (i : I) (p : Fin (Fintype.card J + 1) × I) : ℝ :=
  ∑ x, if smallItemPad i₀ x = p then v i x else 0

noncomputable def smallItemAssignment [Fintype J] (i₀ : I)
    (A : Equiv.Perm (Fin (Fintype.card J + 1) × I)) (x : J) : I :=
  (A.symm (smallItemPad i₀ x)).2

/-- Drop the dummy items after any certified maximum round schedule. -/
theorem small_item_credits_of_optimum [Fintype I] [Fintype J] (i₀ : I) (v : I → J → ℝ)
    {b : ℝ} (hb : 0 ≤ b) (bounds : ∀ i x, 0 ≤ v i x ∧ v i x ≤ b)
    (A : Equiv.Perm (Fin (Fintype.card J + 1) × I))
    (optimal : ∀ P, toLex (paddedObjective (smallItemPaddedValue i₀ v) P) ≤
      toLex (paddedObjective (smallItemPaddedValue i₀ v) A)) :
    (∀ i, 0 ≤ finitePathCredit (paddedDeviation (smallItemPaddedValue i₀ v) A) i ∧
      finitePathCredit (paddedDeviation (smallItemPaddedValue i₀ v) A) i ≤ b) ∧
    EnvyFreeWith (itemBundleValue v (smallItemAssignment i₀ A))
      (finitePathCredit (paddedDeviation (smallItemPaddedValue i₀ v) A)) := by
  classical
  let r := Fintype.card J
  let pad := smallItemPad i₀ (J := J)
  have inject_pad : Function.Injective pad := by
    intro x y eq
    apply (Fintype.equivFin J).injective
    apply Fin.castSucc_injective
    exact congrArg Prod.fst eq
  let padded := smallItemPaddedValue i₀ v
  have one_item (i : I) (p : Fin (r + 1) × I) (x : J) (hx : pad x = p) :
      padded i p = v i x := by
    change (∑ y, if pad y = p then v i y else 0) = v i x
    rw [Finset.sum_eq_single x]
    · simp [hx]
    · intro y _ hy
      exact if_neg (fun he => hy (inject_pad (he.trans hx.symm)))
    · simp
  have padded_bounds (i : I) (j : Fin (r + 1) × I) : 0 ≤ padded i j ∧ padded i j ≤ b := by
    by_cases hz : ∃ x, pad x = j
    · obtain ⟨x, hx⟩ := hz
      rw [one_item i j x hx]
      exact bounds i x
    · have zero : padded i j = 0 := Finset.sum_eq_zero fun x _ => if_neg fun hx => hz ⟨x, hx⟩
      simp [zero, hb]
  obtain ⟨hp, he⟩ := padded_credits_of_optimum padded padded_bounds A optimal
  let assign := smallItemAssignment i₀ A
  refine ⟨hp, ?_⟩
  have bundle (i j : I) : ∑ t : Fin (r + 1), padded i (A (t, j)) = itemBundleValue v assign i j := by
    unfold itemBundleValue
    change (∑ t : Fin (r + 1), ∑ x, if pad x = A (t, j) then v i x else 0) = _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    let tx := (A.symm (pad x)).1
    have ord (t : Fin (r + 1)) : pad x = A (t, j) ↔ tx = t ∧ assign x = j := by
      rw [← Equiv.symm_apply_eq, Prod.ext_iff]
      rfl
    simp only [ord]
    rw [Finset.sum_eq_single tx]
    · simp
    · intro t _ ht
      simp [Ne.symm ht]
    · simp
  intro i j
  have h := he i j
  change (∑ t : Fin (r + 1), padded i (A (t, j))) + _ ≤
    (∑ t : Fin (r + 1), padded i (A (t, i))) + _ at h
  simpa only [bundle] using h

/-- Lemma 2. Every item is assigned to exactly one buyer and the supporting
credits are between zero and the common upper bound on single-item values. -/
theorem small_item_credits [Fintype I] [Fintype J] [Nonempty I] (v : I → J → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (bounds : ∀ i x, 0 ≤ v i x ∧ v i x ≤ b) :
    ∃ assign : J → I, ∃ p : I → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ b) ∧
      EnvyFreeWith (itemBundleValue v assign) p := by
  classical
  let i₀ : I := Classical.choice ‹Nonempty I›
  obtain ⟨A, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun A => toLex (paddedObjective (smallItemPaddedValue i₀ v) A))
    ⟨Equiv.refl _, Finset.mem_univ _⟩
  exact ⟨_, _, small_item_credits_of_optimum i₀ v hb bounds A (fun P => hmax P (Finset.mem_univ _))⟩

end Cake.Cubic.Credits
