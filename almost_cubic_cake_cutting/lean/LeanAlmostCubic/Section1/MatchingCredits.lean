import Mathlib

/-!
# How credits support a matching

This file formalizes the paragraph "How credits support a matching" in Section 1 of
`good_docs/near_cubic.tex` (lines 73–88), together with the subtractive supporting prices that
Section 2.2 uses (lines 210–218).

Buyers and labels are both indexed by `Fin k`. An open graph `G` relates buyers to labels, and an
open matching is a permutation `M` with `G i (M i)` for every buyer `i`.

* We give the arc `M i → j` the length `T i j - T i (M i)` (`arcLen`). Rotating a maximum-weight
  matching along a cycle cannot improve it, so no cycle has positive length
  (`IsMaxOpenMatching.noPosCycle`, `IsMaxOpenMatching.walkLen_closedWalk_nonpos`).
* The least nonnegative credits `leastCredits G T M j` are the largest length of a simple path
  starting at `j`, the empty path included. `k - 1` Bellman–Ford rounds from zero compute them
  (`bfCredits_eq_leastCredits`). They satisfy the supported inequalities, they are the least such
  credits, and some label has credit zero (`leastCredits_spec`).
* A simple path gains at most the sum of the shortfalls, and `M` minimizes this sum. So, if some
  open matching has all shortfalls at most `E`, every shortfall of `M` and every credit is at most
  `k E` (`shortfall_credit_amplification`). The loss of any matching from `M` is the sum of its
  edges' slacks (`matchingWeight_sub_eq_sum_slack`).
* Subtractive prices are the negatives of the credits translated to minimum zero
  (`subtractivePrices`). On the complete graph with row spreads at most `W`, every price is at
  most `W`, and each buyer's best net value lies between the smallest and the largest value in her
  row (`leastCredits_subtractivePrices_complete`).
* Finally, we compute a maximum-weight open matching with exact real arithmetic
  (`maxWeightMatching`). We penalize the missing edges, bring in the rows one at a time, and after
  each row we rotate along the best cycle through its label, which Bellman–Ford finds. Whenever an
  open matching exists, the algorithm returns a maximum-weight open matching after at most
  `4 (k + 1)⁴` steps (`maxWeightMatching_correct_and_steps`).
-/

namespace LeanAlmostCubic.Section1

noncomputable section

open Finset List

/-! ## Walks in a weighted digraph -/

section Walks

variable {V : Type*}

/-- The value of a walk `w = [x₀, x₁, …, x_r]` (listed by its vertices) with arc lengths `A`
and terminal reward `c`: `A x₀ x₁ + ⋯ + A x_{r-1} x_r + c x_r`. -/
def walkVal (A : V → V → ℝ) (c : V → ℝ) : List V → ℝ
  | [] => 0
  | [x] => c x
  | x :: y :: l => A x y + walkVal A c (y :: l)

/-- The length (weight) of a walk, i.e., its value with zero terminal reward. -/
def walkLen (A : V → V → ℝ) (w : List V) : ℝ := walkVal A (fun _ => 0) w

@[simp] lemma walkVal_nil (A : V → V → ℝ) (c : V → ℝ) : walkVal A c [] = 0 := rfl
@[simp] lemma walkVal_singleton (A : V → V → ℝ) (c : V → ℝ) (x : V) :
    walkVal A c [x] = c x := rfl
@[simp] lemma walkVal_cons_cons (A : V → V → ℝ) (c : V → ℝ) (x y : V) (l : List V) :
    walkVal A c (x :: y :: l) = A x y + walkVal A c (y :: l) := rfl
@[simp] lemma walkLen_nil (A : V → V → ℝ) : walkLen A [] = 0 := rfl
@[simp] lemma walkLen_singleton (A : V → V → ℝ) (x : V) : walkLen A [x] = 0 := rfl
@[simp] lemma walkLen_cons_cons (A : V → V → ℝ) (x y : V) (l : List V) :
    walkLen A (x :: y :: l) = A x y + walkLen A (y :: l) := rfl

/-- Splitting a walk at an intermediate vertex `x`. -/
lemma walkVal_append_cons (A : V → V → ℝ) (c : V → ℝ) (l₁ : List V) (x : V)
    (l₂ : List V) :
    walkVal A c (l₁ ++ x :: l₂) = walkLen A (l₁ ++ [x]) + walkVal A c (x :: l₂) := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      simp only [List.cons_append, walkVal_cons_cons, walkLen_cons_cons] at ih ⊢; rw [ih]; ring

/-- Closing a walk with one more arc into `z`. -/
lemma walkLen_append_singleton (A : V → V → ℝ) (z : V) :
    ∀ (x : V) (l : List V), walkLen A (x :: l ++ [z]) = walkVal A (fun e => A e z) (x :: l)
  | x, [] => by simp
  | x, y :: l => by
    simp only [List.cons_append, walkLen_cons_cons, walkVal_cons_cons]
    rw [← List.cons_append, walkLen_append_singleton A z y l]

/-- A potential `p` that dominates the terminal reward bounds the value of every walk. -/
lemma walkVal_le_of_potential {R : V → V → Prop} {A : V → V → ℝ} {c p : V → ℝ}
    (hc : ∀ e, c e ≤ p e) (hp : ∀ x y, R x y → A x y + p y ≤ p x) :
    ∀ (x : V) (l : List V), List.IsChain R (x :: l) → walkVal A c (x :: l) ≤ p x
  | x, [], _ => by simpa using hc x
  | x, y :: l, h => by
    rw [List.isChain_cons_cons] at h
    have := walkVal_le_of_potential hc hp y l h.2
    have := hp x y h.1
    simp only [walkVal_cons_cons]; linarith

/-- Summing the potential inequalities along a walk from `x` to `z`. -/
lemma walkLen_le_sub_of_potential {R : V → V → Prop} {A : V → V → ℝ} {p : V → ℝ}
    (hp : ∀ x y, R x y → A x y + p y ≤ p x) :
    ∀ (x : V) (l : List V) (z : V), List.IsChain R (x :: l ++ [z]) →
      walkLen A (x :: l ++ [z]) ≤ p x - p z
  | x, [], z, h => by
    have := hp x z (List.isChain_pair.mp h)
    simp only [List.cons_append, List.nil_append, walkLen_cons_cons, walkLen_singleton]; linarith
  | x, y :: l, z, h => by
    simp only [List.cons_append, List.isChain_cons_cons] at h
    have h1 := walkLen_le_sub_of_potential hp y l z (by simpa using h.2)
    have h2 := hp x y h.1
    simp only [List.cons_append, walkLen_cons_cons] at h1 ⊢
    linarith

/-- If each arc out of `x` is at most `f x ≥ 0`, a walk is at most the sum of `f` over its
vertices. -/
lemma walkLen_le_sum_of_arc_le {R : V → V → Prop} {A : V → V → ℝ} {f : V → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hA : ∀ x y, R x y → A x y ≤ f x) :
    ∀ (w : List V), List.IsChain R w → walkLen A w ≤ (w.map f).sum
  | [], _ => by simp
  | [x], _ => by simpa using hf x
  | x :: y :: l, h => by
    rw [List.isChain_cons_cons] at h
    have h1 := walkLen_le_sum_of_arc_le hf hA (y :: l) h.2
    have h2 := hA x y h.1
    simp only [walkLen_cons_cons, List.map_cons, List.sum_cons] at h1 ⊢
    linarith

/-- Two length functions that agree on arcs leaving vertices other than `ℓ` give the same
length to a walk that avoids `ℓ`. -/
lemma walkVal_congr {A A' : V → V → ℝ} {c : V → ℝ} {ℓ : V}
    (hA : ∀ x y, x ≠ ℓ → A x y = A' x y) :
    ∀ (w : List V), ℓ ∉ w → walkVal A c w = walkVal A' c w
  | [], _ => rfl
  | [x], _ => rfl
  | x :: y :: l, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [walkVal_cons_cons]
    rw [hA x y (Ne.symm h.1), walkVal_congr hA (y :: l) (by simp [h.2.1, h.2.2])]

/-- No simple cycle has positive length. A simple cycle `x → s₁ → ⋯ → s_m → x` is
recorded by its vertex list `x :: s` without repetition. -/
def NoPosCycle (R : V → V → Prop) (A : V → V → ℝ) : Prop :=
  ∀ (x : V) (s : List V), (x :: s).Nodup → List.IsChain R (x :: s ++ [x]) →
    walkLen A (x :: s ++ [x]) ≤ 0

lemma NoPosCycle.mono {R R' : V → V → Prop} {A : V → V → ℝ} (h : NoPosCycle R A)
    (hR : ∀ x y, R' x y → R x y) : NoPosCycle R' A :=
  fun x s hnd hch => h x s hnd (hch.imp fun a b hab => hR a b hab)

/-! ### Erasing cycles from a walk -/

variable [DecidableEq V]

/-- The suffix of a list starting at the first occurrence of `x`. -/
def cutAt (x : V) : List V → List V
  | [] => []
  | y :: l => if y = x then y :: l else cutAt x l

lemma cutAt_spec (x : V) :
    ∀ r : List V, x ∈ r → ∃ s t, r = s ++ x :: t ∧ cutAt x r = x :: t
  | [], h => by simp at h
  | y :: l, h => by
    by_cases hy : y = x
    · subst hy; exact ⟨[], l, rfl, by simp [cutAt]⟩
    · have hl : x ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hy
        · exact h
      obtain ⟨s, t, h1, h2⟩ := cutAt_spec x l hl
      exact ⟨y :: s, t, by simp [h1], by simp [cutAt, hy, h2]⟩

/-- Loop erasure: scanning the walk from its end, whenever the current vertex already occurs in
the erased rest, the cycle between the two occurrences is cut out. -/
def loopErase : List V → List V
  | [] => []
  | x :: l => if x ∈ loopErase l then cutAt x (loopErase l) else x :: loopErase l

lemma loopErase_cons_head (x : V) (l : List V) : ∃ l', loopErase (x :: l) = x :: l' := by
  unfold loopErase
  split_ifs with h
  · obtain ⟨s, t, -, h2⟩ := cutAt_spec x _ h
    exact ⟨t, h2⟩
  · exact ⟨_, rfl⟩

lemma loopErase_nodup : ∀ l : List V, (loopErase l).Nodup
  | [] => List.nodup_nil
  | x :: l => by
    have ih := loopErase_nodup l
    unfold loopErase
    split_ifs with h
    · obtain ⟨s, t, h1, h2⟩ := cutAt_spec x _ h
      rw [h2]; rw [h1] at ih
      exact ih.of_append_right
    · exact List.nodup_cons.mpr ⟨h, ih⟩

lemma mem_of_mem_loopErase : ∀ (l : List V) (y : V), y ∈ loopErase l → y ∈ l
  | [], y, h => by simp [loopErase] at h
  | x :: l, y, h => by
    unfold loopErase at h
    split_ifs at h with hx
    · obtain ⟨s, t, h1, h2⟩ := cutAt_spec x _ hx
      rw [h2] at h
      rcases List.mem_cons.mp h with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_loopErase l y (by rw [h1]; simp [h]))
    · rcases List.mem_cons.mp h with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_loopErase l y h)

/-- Erasing cycles keeps a walk a walk and, when no simple cycle is positive, does not decrease
its value. -/
lemma loopErase_spec {R : V → V → Prop} {A : V → V → ℝ} (c : V → ℝ)
    (hA : NoPosCycle R A) :
    ∀ l : List V, List.IsChain R l →
      List.IsChain R (loopErase l) ∧ walkVal A c l ≤ walkVal A c (loopErase l)
  | [], _ => by simp [loopErase]
  | [x], _ => by simp [loopErase]
  | x :: y :: l, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨ihc, ihv⟩ := loopErase_spec c hA (y :: l) h.2
    obtain ⟨r', hr'⟩ := loopErase_cons_head y l
    have hnd := loopErase_nodup (y :: l)
    have hchain : List.IsChain R (x :: loopErase (y :: l)) := by
      rw [hr'] at ihc ⊢; exact List.isChain_cons_cons.mpr ⟨h.1, ihc⟩
    have hval : walkVal A c (x :: y :: l) ≤ walkVal A c (x :: loopErase (y :: l)) := by
      rw [hr'] at ihv ⊢; simp only [walkVal_cons_cons]; linarith
    change List.IsChain R (if x ∈ loopErase (y :: l) then _ else _) ∧
      walkVal A c (x :: y :: l) ≤ walkVal A c (if x ∈ loopErase (y :: l) then _ else _)
    split_ifs with hx
    · obtain ⟨s, t, h1, h2⟩ := cutAt_spec x _ hx
      rw [h2]
      rw [h1] at hchain hval hnd
      have hcyc : walkLen A (x :: s ++ [x]) ≤ 0 := by
        apply hA
        · rw [List.nodup_append] at hnd
          refine List.nodup_cons.mpr ⟨fun hs => ?_, hnd.1⟩
          exact hnd.2.2 x hs x List.mem_cons_self rfl
        · refine hchain.infix ⟨[], t, ?_⟩
          simp
      have hsplit := walkVal_append_cons A c (x :: s) x t
      simp only [List.cons_append] at hsplit hchain hval
      refine ⟨hchain.infix ⟨x :: s, [], by simp⟩, ?_⟩
      rw [hsplit] at hval
      simp only [List.cons_append] at hcyc
      linarith
    · exact ⟨hchain, hval⟩

end Walks


/-! ### Rotating along a simple cycle -/

section Cycle

variable {V : Type*}

lemma walkLen_cons_of_ne_nil (A : V → V → ℝ) (a : V) (l : List V) (hl : l ≠ []) :
    walkLen A (a :: l) = A a (l.head hl) + walkLen A l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => simp

/-- The length of a walk `w ++ [z]` as a sum over its arcs. -/
lemma walkLen_append_singleton_eq_sum (A : V → V → ℝ) (z : V) : ∀ w : List V,
    walkLen A (w ++ [z]) = ∑ i : Fin w.length, A (w.get i) ((w ++ [z]).getD ((i : ℕ) + 1) z)
  | [] => by simp
  | a :: w => by
    rw [List.cons_append, walkLen_cons_of_ne_nil A a (w ++ [z]) (by simp),
      walkLen_append_singleton_eq_sum A z w]
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := w.length) _).symm
    congr 1
    cases w <;> simp

lemma getD_append_succ_eq_mod (x : V) (s : List V) (i : ℕ) (hi : i < (x :: s).length) :
    (x :: s ++ [x]).getD (i + 1) x =
      (x :: s)[(i + 1) % (x :: s).length]'(Nat.mod_lt _ (by simp)) := by
  have hlen : i + 1 < (x :: s ++ [x]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hi ⊢; omega
  rw [List.getD_eq_getElem _ _ hlen]
  rcases Nat.lt_or_ge (i + 1) (x :: s).length with h | h
  · rw [List.getElem_append_left h]
    simp only [Nat.mod_eq_of_lt h]
  · have hi' : i + 1 = (x :: s).length := by omega
    rw [List.getElem_concat_length hi']
    simp [hi']

variable [DecidableEq V]

/-- Every arc `v → σ v` of the rotation along a simple cycle is an arc of the digraph, provided
that every vertex has a loop. -/
lemma formPerm_arc {R : V → V → Prop} (hR : ∀ v, R v v) (x : V) (s : List V)
    (hnd : (x :: s).Nodup) (hch : List.IsChain R (x :: s ++ [x])) :
    ∀ v, R v ((x :: s).formPerm v) := by
  intro v
  by_cases hv : v ∈ x :: s
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    rw [List.formPerm_apply_getElem _ hnd, ← getD_append_succ_eq_mod x s i hi]
    have hlen : i + 1 < (x :: s ++ [x]).length := by
      simp only [List.length_append, List.length_singleton] at hi ⊢; omega
    have hch' := List.isChain_iff_getElem.mp hch i hlen
    rwa [List.getElem_append_left hi, ← List.getD_eq_getElem _ x hlen] at hch'
  · rw [List.formPerm_apply_of_notMem hv]; exact hR v

variable [Fintype V]

lemma sum_formPerm_eq_sum_get (f : V → V → ℝ) (hf : ∀ v, f v v = 0) (l : List V)
    (hl : l.Nodup) :
    ∑ v, f v (l.formPerm v) = ∑ i : Fin l.length, f (l.get i) (l.formPerm (l.get i)) := by
  rw [← Finset.sum_subset (Finset.subset_univ l.toFinset)]
  · rw [List.sum_toFinset _ hl]
    suffices h : ∀ g : V → ℝ, (l.map g).sum = ∑ i : Fin l.length, g (l.get i) from h _
    intro g
    conv_lhs => rw [← List.ofFn_getElem (xs := l)]
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  · intro v _ hv
    rw [List.formPerm_apply_of_notMem (by simpa using hv), hf]

/-- Rotating along a simple cycle changes the total length of the arcs `v → σ v` by exactly the
length of the cycle. -/
lemma sum_formPerm_eq_walkLen (A : V → V → ℝ) (hA : ∀ v, A v v = 0) (x : V) (s : List V)
    (hnd : (x :: s).Nodup) : ∑ v, A v ((x :: s).formPerm v) = walkLen A (x :: s ++ [x]) := by
  rw [sum_formPerm_eq_sum_get A hA _ hnd, walkLen_append_singleton_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.get_eq_getElem, List.formPerm_apply_getElem _ hnd, getD_append_succ_eq_mod x s i i.2]

end Cycle

/-! ## Bellman–Ford relaxation with explicit walks

We work over the labels `Fin k`. A state assigns to each vertex `x` a value and a walk starting
at `x` that attains it. A relaxation round scans, for every vertex `x`, all arcs `x → y` in the
fixed order of `List.finRange k`, and replaces the entry of `x` by `A x y` plus the entry of `y`
whenever this is strictly larger. -/

section BellmanFord

variable {k : ℕ} (R : Fin k → Fin k → Prop) [DecidableRel R] (A : Fin k → Fin k → ℝ)
  (c : Fin k → ℝ)

/-- One relaxation of the entry of `x` along the arc `x → y`. -/
def relaxStep (st : Fin k → ℝ × List (Fin k)) (x : Fin k) (acc : ℝ × List (Fin k))
    (y : Fin k) :
    ℝ × List (Fin k) :=
  if R x y ∧ acc.1 < A x y + (st y).1 then (A x y + (st y).1, x :: (st y).2) else acc

/-- One Bellman–Ford round: every vertex is relaxed along all its outgoing arcs. -/
def bfStep (st : Fin k → ℝ × List (Fin k)) : Fin k → ℝ × List (Fin k) :=
  fun x => (List.finRange k).foldl (relaxStep R A st x) (st x)

/-- `n` Bellman–Ford rounds, starting from the empty walks with their terminal rewards `c`. -/
def bfIter : ℕ → Fin k → ℝ × List (Fin k)
  | 0 => fun x => (c x, [x])
  | n + 1 => bfStep R A (bfIter n)

variable {R A}

lemma foldl_relaxStep_spec (st : Fin k → ℝ × List (Fin k)) (x : Fin k) :
    ∀ (L : List (Fin k)) (acc : ℝ × List (Fin k)),
      acc.1 ≤ (L.foldl (relaxStep R A st x) acc).1 ∧
      (∀ y ∈ L, R x y → A x y + (st y).1 ≤ (L.foldl (relaxStep R A st x) acc).1) ∧
      (L.foldl (relaxStep R A st x) acc = acc ∨
        ∃ y, R x y ∧ L.foldl (relaxStep R A st x) acc = (A x y + (st y).1, x :: (st y).2))
  | [], acc => by simp
  | y :: L, acc => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := foldl_relaxStep_spec st x L (relaxStep R A st x acc y)
    have hy1 : acc.1 ≤ (relaxStep R A st x acc y).1 := by
      unfold relaxStep; split_ifs with h
      · exact h.2.le
      · exact le_rfl
    have hy2 : R x y → A x y + (st y).1 ≤ (relaxStep R A st x acc y).1 := by
      intro hR; unfold relaxStep; split_ifs with h
      · exact le_rfl
      · simp only [not_and, not_lt] at h; exact h hR
    refine ⟨hy1.trans h1, ?_, ?_⟩
    · intro z hz hR
      rcases List.mem_cons.mp hz with rfl | hz
      · exact (hy2 hR).trans h1
      · exact h2 z hz hR
    · rcases h3 with h3 | h3
      · rw [h3]; unfold relaxStep; split_ifs with h
        · exact Or.inr ⟨y, h.1, rfl⟩
        · exact Or.inl rfl
      · exact Or.inr h3

/-- The entries of a state are attained by walks of at most `n` arcs. -/
def BFGood (n : ℕ) (st : Fin k → ℝ × List (Fin k)) : Prop :=
  ∀ x, ∃ l, (st x).2 = x :: l ∧ List.IsChain R (x :: l) ∧ l.length ≤ n ∧
    (st x).1 = walkVal A c (x :: l)

/-- The entries of a state dominate the values of all walks of at most `n` arcs. -/
def BFUpper (n : ℕ) (st : Fin k → ℝ × List (Fin k)) : Prop :=
  ∀ x l, List.IsChain R (x :: l) → l.length ≤ n → walkVal A c (x :: l) ≤ (st x).1

lemma bfIter_succ_apply (n : ℕ) (x : Fin k) : bfIter R A c (n + 1) x =
    (List.finRange k).foldl (relaxStep R A (bfIter R A c n) x) (bfIter R A c n x) := rfl

lemma bfIter_good : ∀ n, BFGood (R := R) (A := A) c n (bfIter R A c n)
  | 0 => fun x => ⟨[], rfl, List.isChain_singleton x, le_rfl, rfl⟩
  | n + 1 => by
    intro x
    have ih := bfIter_good n
    obtain ⟨-, -, h3⟩ := foldl_relaxStep_spec (R := R) (A := A) (bfIter R A c n) x
      (List.finRange k) (bfIter R A c n x)
    rw [bfIter_succ_apply]
    rcases h3 with h3 | ⟨y, hxy, h3⟩
    · rw [h3]
      obtain ⟨l, h1, h2, h4, h5⟩ := ih x
      exact ⟨l, h1, h2, by omega, h5⟩
    · rw [h3]
      obtain ⟨l, h1, h2, h4, h5⟩ := ih y
      refine ⟨y :: l, by rw [h1], List.isChain_cons_cons.mpr ⟨hxy, h2⟩,
        by simp only [List.length_cons]; omega, ?_⟩
      simp only [walkVal_cons_cons, h5]

lemma bfIter_upper : ∀ n, BFUpper (R := R) (A := A) c n (bfIter R A c n)
  | 0 => by
    intro x l _ hl
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)]
    simp [bfIter]
  | n + 1 => by
    intro x l hch hl
    have ih := bfIter_upper n
    obtain ⟨h1, h2, -⟩ := foldl_relaxStep_spec (R := R) (A := A) (bfIter R A c n) x
      (List.finRange k) (bfIter R A c n x)
    rw [bfIter_succ_apply]
    cases l with
    | nil => exact (ih x [] (List.isChain_singleton x) (Nat.zero_le _)).trans h1
    | cons y l =>
      rw [List.isChain_cons_cons] at hch
      have := ih y l hch.2 (by simp only [List.length_cons] at hl; omega)
      have := h2 y (List.mem_finRange y) hch.1
      simp only [walkVal_cons_cons]; linarith

/-- After `k - 1` rounds, and when no simple cycle is positive, every entry is the maximum value
of a walk from its vertex. -/
theorem bfIter_isGreatest (hA : NoPosCycle R A) (x : Fin k) :
    (∃ l, (bfIter R A c (k - 1) x).2 = x :: l ∧ List.IsChain R (x :: l) ∧
      (bfIter R A c (k - 1) x).1 = walkVal A c (x :: l)) ∧
    ∀ l, List.IsChain R (x :: l) → walkVal A c (x :: l) ≤ (bfIter R A c (k - 1) x).1 := by
  refine ⟨?_, fun l hch => ?_⟩
  · obtain ⟨l, h1, h2, -, h4⟩ := bfIter_good (R := R) (A := A) c (k - 1) x
    exact ⟨l, h1, h2, h4⟩
  · obtain ⟨hch', hval⟩ := loopErase_spec c hA (x :: l) hch
    obtain ⟨l', hl'⟩ := loopErase_cons_head x l
    have hnd := loopErase_nodup (x :: l)
    rw [hl'] at hch' hval hnd
    have hlen : (x :: l').length ≤ k := by
      simpa using hnd.length_le_card
    have := bfIter_upper (R := R) (A := A) c (k - 1) x l' hch'
      (by simp only [List.length_cons] at hlen; omega)
    linarith

end BellmanFord

/-! ## Open matchings and shortfalls -/

section Matchings

variable {k : ℕ}

/-- A matching (a bijection from buyers to labels) is open if it uses only open edges. -/
def IsOpenMatching (G : Fin k → Fin k → Prop) (M : Equiv.Perm (Fin k)) : Prop :=
  ∀ i, G i (M i)

/-- The weight `∑ᵢ T i (M i)` of a matching. -/
def matchingWeight (T : Fin k → Fin k → ℝ) (M : Equiv.Perm (Fin k)) : ℝ := ∑ i, T i (M i)

/-- A maximum-weight open matching. -/
def IsMaxOpenMatching (G : Fin k → Fin k → Prop) (T : Fin k → Fin k → ℝ)
    (M : Equiv.Perm (Fin k)) : Prop :=
  IsOpenMatching G M ∧ ∀ M', IsOpenMatching G M' → matchingWeight T M' ≤ matchingWeight T M

variable (G : Fin k → Fin k → Prop) [DecidableRel G] (T : Fin k → Fin k → ℝ)

/-- Buyer `i`'s largest value of a label joined to her by an open edge (zero if there is
none). -/
def rowMax (i : Fin k) : ℝ :=
  if h : (univ.filter (G i)).Nonempty then (univ.filter (G i)).sup' h (T i) else 0

variable {G T}

lemma le_rowMax {i j : Fin k} (h : G i j) : T i j ≤ rowMax G T i := by
  have hj : j ∈ univ.filter (G i) := by simp [h]
  have hne : (univ.filter (G i)).Nonempty := ⟨j, hj⟩
  simp only [rowMax, hne, dite_true]
  exact le_sup' (T i) hj

lemma exists_rowMax_eq {i : Fin k} (h : ∃ j, G i j) : ∃ j, G i j ∧ rowMax G T i = T i j := by
  obtain ⟨j, hj⟩ := h
  have hne : (univ.filter (G i)).Nonempty := ⟨j, by simp [hj]⟩
  obtain ⟨j', hj', heq⟩ := exists_mem_eq_sup' hne (T i)
  refine ⟨j', by simpa using hj', ?_⟩
  simp only [rowMax, hne, dite_true]; exact heq

variable (G T)

/-- Buyer `i`'s shortfall under `M`: her open row maximum minus the value of her label. -/
def shortfall (M : Equiv.Perm (Fin k)) (i : Fin k) : ℝ := rowMax G T i - T i (M i)

variable {G T}

lemma shortfall_nonneg {M : Equiv.Perm (Fin k)} (hM : IsOpenMatching G M) (i : Fin k) :
    0 ≤ shortfall G T M i := by
  have := le_rowMax (T := T) (hM i); unfold shortfall; linarith

/-- The sum of the shortfalls is the sum of the row maxima minus the matching weight. -/
lemma sum_shortfall (M : Equiv.Perm (Fin k)) :
    ∑ i, shortfall G T M i = (∑ i, rowMax G T i) - matchingWeight T M := by
  simp [shortfall, matchingWeight, Finset.sum_sub_distrib]

omit [DecidableRel G] in
/-- If an open matching exists, so does a maximum-weight one. -/
theorem exists_isMaxOpenMatching (h : ∃ M₀, IsOpenMatching G M₀) :
    ∃ M, IsMaxOpenMatching G T M := by
  classical
  obtain ⟨M₀, hM₀⟩ := h
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image (univ.filter (IsOpenMatching G))
    (matchingWeight T) ⟨M₀, by simp [hM₀]⟩
  exact ⟨M, by simpa using hM, fun M' hM' => hmax M' (by simp [hM'])⟩

/-- A maximum-weight open matching minimizes the sum of the shortfalls. -/
theorem IsMaxOpenMatching.sum_shortfall_le {M M' : Equiv.Perm (Fin k)}
    (hM : IsMaxOpenMatching G T M) (hM' : IsOpenMatching G M') :
    ∑ i, shortfall G T M i ≤ ∑ i, shortfall G T M' i := by
  rw [sum_shortfall, sum_shortfall]; have := hM.2 M' hM'; linarith

end Matchings

/-! ## The residual digraph of a matching -/

section Residual

variable {k : ℕ} (G : Fin k → Fin k → Prop) (T : Fin k → Fin k → ℝ)
  (M : Equiv.Perm (Fin k))

/-- The residual arc `ℓ → j`: the buyer holding label `ℓ` has an open edge to `j`. -/
def resArc (ℓ j : Fin k) : Prop := G (M.symm ℓ) j

instance [DecidableRel G] : DecidableRel (resArc G M) :=
  fun ℓ j => inferInstanceAs (Decidable (G (M.symm ℓ) j))

/-- The length of the residual arc `ℓ → j`: what the buyer holding `ℓ` gains by switching to
`j`. -/
def arcLen (ℓ j : Fin k) : ℝ := T (M.symm ℓ) j - T (M.symm ℓ) ℓ

lemma arcLen_self (ℓ : Fin k) : arcLen T M ℓ ℓ = 0 := sub_self _

variable {G M}

lemma resArc_self (hM : IsOpenMatching G M) (ℓ : Fin k) : resArc G M ℓ ℓ := by
  simpa [resArc] using hM (M.symm ℓ)

variable (M)

/-- Rotating the labels of `M` by `σ` changes the weight by the total length of the arcs
`ℓ → σ ℓ`. -/
lemma matchingWeight_trans (σ : Equiv.Perm (Fin k)) :
    matchingWeight T (M.trans σ) = matchingWeight T M + ∑ ℓ, arcLen T M ℓ (σ ℓ) := by
  rw [← Equiv.sum_comp M (fun ℓ => arcLen T M ℓ (σ ℓ))]
  simp [matchingWeight, arcLen, Finset.sum_sub_distrib]

variable (G) {M}

lemma isOpenMatching_trans (σ : Equiv.Perm (Fin k)) (h : ∀ ℓ, resArc G M ℓ (σ ℓ)) :
    IsOpenMatching G (M.trans σ) := by
  intro i; simpa [resArc] using h (M i)

variable {G}

/-- No cycle has positive length, since rotating along it would improve a maximum-weight
matching. -/
theorem IsMaxOpenMatching.noPosCycle (hM : IsMaxOpenMatching G T M) :
    NoPosCycle (resArc G M) (arcLen T M) := by
  intro x s hnd hch
  have harc := formPerm_arc (resArc_self hM.1) x s hnd hch
  have := hM.2 _ (isOpenMatching_trans G _ harc)
  rw [matchingWeight_trans, sum_formPerm_eq_walkLen _ (arcLen_self T M) x s hnd] at this
  linarith

end Residual

/-! ## The least nonnegative credits -/

section Credits

variable {k : ℕ} (G : Fin k → Fin k → Prop) [DecidableRel G] (T : Fin k → Fin k → ℝ)
  (M : Equiv.Perm (Fin k))

/-- The simple paths of the residual digraph starting at label `j`, listed by their labels. -/
def simplePaths (j : Fin k) : Finset (List (Fin k)) :=
  ((univ : Finset {l : List (Fin k) // l.Nodup}).map (Function.Embedding.subtype _)).filter
    (fun w => w.head? = some j ∧ List.IsChain (resArc G M) w)

lemma mem_simplePaths {j : Fin k} {w : List (Fin k)} :
    w ∈ simplePaths G M j ↔ w.Nodup ∧ w.head? = some j ∧ List.IsChain (resArc G M) w := by
  simp [simplePaths]

lemma singleton_mem_simplePaths (j : Fin k) : [j] ∈ simplePaths G M j :=
  (mem_simplePaths G M).mpr ⟨List.nodup_singleton j, rfl, List.isChain_singleton j⟩

/-- The least nonnegative credits: `p j` is the maximum length of a simple path starting at
label `j`, the empty path included. -/
def leastCredits (j : Fin k) : ℝ :=
  (simplePaths G M j).sup' ⟨[j], singleton_mem_simplePaths G M j⟩ (walkLen (arcLen T M))

/-- The credits computed by `k - 1` Bellman–Ford rounds from zero. -/
def bfCredits (j : Fin k) : ℝ := (bfIter (resArc G M) (arcLen T M) (fun _ => 0) (k - 1) j).1

/-- The supported inequalities `T i j + p j ≤ T i (M i) + p (M i)` for all open edges. -/
def SupportsMatching (p : Fin k → ℝ) : Prop :=
  ∀ i j, G i j → T i j + p j ≤ T i (M i) + p (M i)

/-- The supported slack `s_T(i,j) = T i (M i) + p (M i) - p j - T i j`. -/
def supportedSlack (p : Fin k → ℝ) (i j : Fin k) : ℝ := T i (M i) + p (M i) - p j - T i j

variable {G T M}

lemma exists_path_eq_leastCredits (j : Fin k) :
    ∃ l, (j :: l).Nodup ∧ List.IsChain (resArc G M) (j :: l) ∧
      leastCredits G T M j = walkLen (arcLen T M) (j :: l) := by
  obtain ⟨w, hw, heq⟩ := exists_mem_eq_sup' ⟨[j], singleton_mem_simplePaths G M j⟩
    (walkLen (arcLen T M))
  obtain ⟨hnd, hhead, hch⟩ := (mem_simplePaths G M).mp hw
  cases w with
  | nil => simp at hhead
  | cons x l =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    exact ⟨l, hnd, hch, heq⟩

lemma walkLen_le_leastCredits_of_nodup {j : Fin k} {l : List (Fin k)} (hnd : (j :: l).Nodup)
    (hch : List.IsChain (resArc G M) (j :: l)) :
    walkLen (arcLen T M) (j :: l) ≤ leastCredits G T M j :=
  le_sup' (walkLen (arcLen T M)) ((mem_simplePaths G M).mpr ⟨hnd, rfl, hch⟩)

/-- When no cycle is positive, every walk starting at `j` is at most `p j`: erase its cycles. -/
lemma walkLen_le_leastCredits (hA : NoPosCycle (resArc G M) (arcLen T M)) {j : Fin k}
    {l : List (Fin k)} (hch : List.IsChain (resArc G M) (j :: l)) :
    walkLen (arcLen T M) (j :: l) ≤ leastCredits G T M j := by
  obtain ⟨hch', hval⟩ := loopErase_spec (fun _ => 0) hA (j :: l) hch
  obtain ⟨l', hl'⟩ := loopErase_cons_head j l
  have hnd := loopErase_nodup (j :: l)
  rw [hl'] at hch' hval hnd
  exact hval.trans (walkLen_le_leastCredits_of_nodup hnd hch')

/-- `k - 1` Bellman–Ford rounds from zero compute the least nonnegative credits. -/
theorem bfCredits_eq_leastCredits (hM : IsMaxOpenMatching G T M) :
    bfCredits G T M = leastCredits G T M := by
  funext j
  obtain ⟨⟨l, -, hch, hval⟩, hup⟩ := bfIter_isGreatest (fun _ => 0) hM.noPosCycle j
  apply le_antisymm
  · rw [bfCredits, hval]; exact walkLen_le_leastCredits hM.noPosCycle hch
  · obtain ⟨l', -, hch', heq⟩ := exists_path_eq_leastCredits (G := G) (T := T) (M := M) j
    rw [heq]; exact hup l' hch'

/-- The empty path gives `0 ≤ p j`. -/
theorem leastCredits_nonneg (j : Fin k) : 0 ≤ leastCredits G T M j :=
  walkLen_le_leastCredits_of_nodup (List.nodup_singleton j) (List.isChain_singleton j)

/-- Prepending the arc `M i → j` to a path attaining `p j` and erasing cycles gives the supported
inequality. -/
theorem leastCredits_supported (hM : IsMaxOpenMatching G T M) :
    SupportsMatching G T M (leastCredits G T M) := by
  intro i j hij
  obtain ⟨l, -, hch, heq⟩ := exists_path_eq_leastCredits (G := G) (T := T) (M := M) j
  have hch' : List.IsChain (resArc G M) (M i :: j :: l) :=
    List.isChain_cons_cons.mpr ⟨by simpa [resArc] using hij, hch⟩
  have := walkLen_le_leastCredits hM.noPosCycle hch'
  rw [walkLen_cons_cons, ← heq] at this
  simp only [arcLen, Equiv.symm_apply_apply] at this
  linarith

omit [DecidableRel G] in
/-- With credits satisfying the supported inequalities, every closed walk of the residual digraph
has length at most zero. -/
lemma walkLen_closedWalk_nonpos_of_supported {p : Fin k → ℝ} (hp : SupportsMatching G T M p)
    (x : Fin k)
    (l : List (Fin k)) (hch : List.IsChain (resArc G M) (x :: l ++ [x])) :
    walkLen (arcLen T M) (x :: l ++ [x]) ≤ 0 := by
  have := walkLen_le_sub_of_potential (R := resArc G M) (A := arcLen T M) (p := p)
    (fun ℓ y hℓy => by
      have := hp (M.symm ℓ) y hℓy
      simp only [Equiv.apply_symm_apply] at this
      unfold arcLen; linarith) x l x hch
  linarith

omit [DecidableRel G] in
/-- For a maximum-weight open matching, every closed walk of the residual digraph, simple or not,
has length at most zero. -/
theorem IsMaxOpenMatching.walkLen_closedWalk_nonpos (hM : IsMaxOpenMatching G T M) (x : Fin k)
    (l : List (Fin k)) (hch : List.IsChain (resArc G M) (x :: l ++ [x])) :
    walkLen (arcLen T M) (x :: l ++ [x]) ≤ 0 := by
  classical
  exact walkLen_closedWalk_nonpos_of_supported (leastCredits_supported hM) x l hch

omit [DecidableRel G] in
lemma supportedSlack_nonneg {p : Fin k → ℝ} (hp : SupportsMatching G T M p) {i j : Fin k}
    (hij : G i j) : 0 ≤ supportedSlack T M p i j := by
  have := hp i j hij; unfold supportedSlack; linarith

lemma supportedSlack_self (p : Fin k → ℝ) (i : Fin k) : supportedSlack T M p i (M i) = 0 := by
  unfold supportedSlack; ring

/-- Minimality: any nonnegative credits satisfying the supported inequalities dominate `p`
(sum the inequalities along a path attaining `p j`). -/
theorem leastCredits_le {p' : Fin k → ℝ} (hp0 : ∀ j, 0 ≤ p' j)
    (hp : SupportsMatching G T M p')
    (j : Fin k) : leastCredits G T M j ≤ p' j := by
  obtain ⟨l, -, hch, heq⟩ := exists_path_eq_leastCredits (G := G) (T := T) (M := M) j
  rw [heq]
  refine walkVal_le_of_potential (R := resArc G M) hp0 (fun ℓ y hℓy => ?_) j l hch
  have := hp (M.symm ℓ) y hℓy
  simp only [Equiv.apply_symm_apply] at this
  unfold arcLen; linarith

/-- Some label has credit zero. -/
theorem exists_leastCredits_eq_zero (hk : 0 < k) (hM : IsMaxOpenMatching G T M) :
    ∃ j₀, leastCredits G T M j₀ = 0 := by
  obtain ⟨j₀, -, hj₀⟩ :=
    exists_min_image univ (leastCredits G T M) ⟨⟨0, hk⟩, mem_univ _⟩
  refine ⟨j₀, le_antisymm ?_ (leastCredits_nonneg j₀)⟩
  have hp := leastCredits_supported hM
  have := leastCredits_le (G := G) (T := T) (M := M)
    (p' := fun j => leastCredits G T M j - leastCredits G T M j₀)
    (fun j => by have := hj₀ j (mem_univ j); linarith)
    (fun i j hij => by have := hp i j hij; linarith) j₀
  linarith

/-- A simple path gains at most the sum of the buyers' shortfalls. -/
theorem leastCredits_le_sum_shortfall (hM : IsOpenMatching G M) (j : Fin k) :
    leastCredits G T M j ≤ ∑ i, shortfall G T M i := by
  obtain ⟨l, hnd, hch, heq⟩ := exists_path_eq_leastCredits (G := G) (T := T) (M := M) j
  rw [heq]
  have hf : ∀ ℓ, 0 ≤ shortfall G T M (M.symm ℓ) := fun ℓ => shortfall_nonneg hM _
  refine (walkLen_le_sum_of_arc_le (R := resArc G M)
    (f := fun ℓ => shortfall G T M (M.symm ℓ)) hf
    (fun ℓ y hℓy => ?_) _ hch).trans ?_
  · have := le_rowMax (G := G) (T := T) (i := M.symm ℓ) hℓy
    simp only [shortfall, arcLen, Equiv.apply_symm_apply]; linarith
  · rw [← List.sum_toFinset _ hnd, ← Equiv.sum_comp M.symm (shortfall G T M)]
    exact Finset.sum_le_univ_sum_of_nonneg hf

/-- Amplification: if some open matching has all shortfalls at most `E`, then each shortfall of
a maximum-weight matching and each credit is at most `k E`. -/
theorem shortfall_credit_amplification (hM : IsMaxOpenMatching G T M) {M₀ : Equiv.Perm (Fin k)}
    (hM₀ : IsOpenMatching G M₀) {E : ℝ} (hE : ∀ i, shortfall G T M₀ i ≤ E) :
    (∑ i, shortfall G T M i ≤ ∑ i, shortfall G T M₀ i) ∧
    (∑ i, shortfall G T M₀ i ≤ (k : ℝ) * E) ∧
    (∀ i, shortfall G T M i ≤ (k : ℝ) * E) ∧
    (∀ j, leastCredits G T M j ≤ (k : ℝ) * E) := by
  have h1 := hM.sum_shortfall_le hM₀
  have h2 : ∑ i, shortfall G T M₀ i ≤ (k : ℝ) * E := by
    calc ∑ i, shortfall G T M₀ i ≤ ∑ _i : Fin k, E := Finset.sum_le_sum fun i _ => hE i
      _ = (k : ℝ) * E := by simp
  refine ⟨h1, h2, fun i => ?_, fun j => ?_⟩
  · exact (Finset.single_le_sum (fun i _ => shortfall_nonneg hM.1 i) (mem_univ i)).trans
      (h1.trans h2)
  · exact (leastCredits_le_sum_shortfall hM.1 j).trans (h1.trans h2)

/-- The loss of any matching from `M` is the sum of its edges' supported slacks. -/
theorem matchingWeight_sub_eq_sum_slack (p : Fin k → ℝ) (M' : Equiv.Perm (Fin k)) :
    matchingWeight T M - matchingWeight T M' = ∑ i, supportedSlack T M p i (M' i) := by
  have h1 : ∑ i, p (M i) = ∑ j, p j := Equiv.sum_comp M p
  have h2 : ∑ i, p (M' i) = ∑ j, p j := Equiv.sum_comp M' p
  simp only [supportedSlack, matchingWeight, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2]
  ring

omit [DecidableRel G] in
/-- Conversely, credits satisfying the supported inequalities certify that an open matching has
maximum weight. -/
theorem isMaxOpenMatching_of_supported {p : Fin k → ℝ} (hM : IsOpenMatching G M)
    (hp : SupportsMatching G T M p) : IsMaxOpenMatching G T M := by
  refine ⟨hM, fun M' hM' => ?_⟩
  have := matchingWeight_sub_eq_sum_slack (T := T) (M := M) p M'
  have : 0 ≤ ∑ i, supportedSlack T M p i (M' i) :=
    Finset.sum_nonneg fun i _ => supportedSlack_nonneg hp (hM' i)
  linarith

/-- The least nonnegative credits of a maximum-weight open matching, collected: `k - 1`
Bellman–Ford rounds compute them, they are nonnegative and supported, the slacks are nonnegative
on open edges and zero on matched edges, they are the least such credits, and some label has
credit zero. -/
theorem leastCredits_spec (hM : IsMaxOpenMatching G T M) :
    bfCredits G T M = leastCredits G T M ∧
    (∀ j, 0 ≤ leastCredits G T M j) ∧
    SupportsMatching G T M (leastCredits G T M) ∧
    (∀ i j, G i j → 0 ≤ supportedSlack T M (leastCredits G T M) i j) ∧
    (∀ i, supportedSlack T M (leastCredits G T M) i (M i) = 0) ∧
    (∀ p' : Fin k → ℝ, (∀ j, 0 ≤ p' j) → SupportsMatching G T M p' →
      ∀ j, leastCredits G T M j ≤ p' j) ∧
    (0 < k → ∃ j₀, leastCredits G T M j₀ = 0) :=
  ⟨bfCredits_eq_leastCredits hM, leastCredits_nonneg, leastCredits_supported hM,
    fun _ _ hij => supportedSlack_nonneg (leastCredits_supported hM) hij,
    supportedSlack_self _, fun _ hp0 hp => leastCredits_le hp0 hp,
    fun hk => exists_leastCredits_eq_zero hk hM⟩

end Credits

/-! ## Subtractive supporting prices -/

section Prices

variable {k : ℕ}

/-- The largest credit (zero when there are no labels). -/
def topCredit (p : Fin k → ℝ) : ℝ :=
  if h : (univ : Finset (Fin k)).Nonempty then univ.sup' h p else 0

/-- Subtractive prices: the negatives of the credits, translated to minimum zero,
`q j = max_ℓ p ℓ - p j`. -/
def subtractivePrices (p : Fin k → ℝ) (j : Fin k) : ℝ := topCredit p - p j

lemma le_topCredit (p : Fin k → ℝ) (j : Fin k) : p j ≤ topCredit p := by
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨j, mem_univ j⟩
  simp only [topCredit, hne, dite_true]
  exact le_sup' p (mem_univ j)

lemma exists_eq_topCredit (hk : 0 < k) (p : Fin k → ℝ) : ∃ j₀, p j₀ = topCredit p := by
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
  obtain ⟨j₀, -, h⟩ := exists_mem_eq_sup' hne p
  exact ⟨j₀, by simp only [topCredit, hne, dite_true]; exact h.symm⟩

lemma subtractivePrices_eq_sup' (p : Fin k → ℝ) (h : (univ : Finset (Fin k)).Nonempty)
    (j : Fin k) : subtractivePrices p j = univ.sup' h p - p j := by
  simp only [subtractivePrices, topCredit, h, dite_true]

lemma subtractivePrices_nonneg (p : Fin k → ℝ) (j : Fin k) : 0 ≤ subtractivePrices p j := by
  have := le_topCredit p j; unfold subtractivePrices; linarith

lemma exists_subtractivePrices_eq_zero (hk : 0 < k) (p : Fin k → ℝ) :
    ∃ j₀, subtractivePrices p j₀ = 0 := by
  obtain ⟨j₀, h⟩ := exists_eq_topCredit hk p
  exact ⟨j₀, by unfold subtractivePrices; linarith⟩

variable {G : Fin k → Fin k → Prop} {T : Fin k → Fin k → ℝ} {M : Equiv.Perm (Fin k)}

/-- Every buyer is matched to a net favorite: `T i j - q j ≤ T i (M i) - q (M i)` on open
edges. -/
lemma subtractivePrices_supported {p : Fin k → ℝ} (hp : SupportsMatching G T M p) {i j : Fin k}
    (hij : G i j) :
    T i j - subtractivePrices p j ≤ T i (M i) - subtractivePrices p (M i) := by
  have := hp i j hij; unfold subtractivePrices; linarith

/-- On the complete graph, if every row has raw spread at most `W`, then every subtractive price
is at most `W`, by comparison with a free copy. -/
theorem subtractivePrices_le_of_spread (hk : 0 < k) (hG : ∀ i j, G i j) {p : Fin k → ℝ}
    (hp : SupportsMatching G T M p) {W : ℝ} (hW : ∀ i j₁ j₂, |T i j₁ - T i j₂| ≤ W)
    (j : Fin k) :
    subtractivePrices p j ≤ W := by
  obtain ⟨j₀, hj₀⟩ := exists_subtractivePrices_eq_zero hk p
  have h := subtractivePrices_supported hp (hG (M.symm j) j₀)
  simp only [Equiv.apply_symm_apply, hj₀] at h
  have := le_abs_self (T (M.symm j) j - T (M.symm j) j₀)
  have := hW (M.symm j) j j₀
  linarith

/-- On the complete graph, a buyer's best net value lies between the smallest and the largest
raw value in her row. -/
theorem netValue_mem_row_range (hk : 0 < k) (hG : ∀ i j, G i j) {p : Fin k → ℝ}
    (hp : SupportsMatching G T M p) (i : Fin k) :
    univ.inf' ⟨i, mem_univ i⟩ (T i) ≤ T i (M i) - subtractivePrices p (M i) ∧
    T i (M i) - subtractivePrices p (M i) ≤ univ.sup' ⟨i, mem_univ i⟩ (T i) := by
  obtain ⟨j₀, hj₀⟩ := exists_subtractivePrices_eq_zero hk p
  have h := subtractivePrices_supported hp (hG i j₀)
  rw [hj₀, sub_zero] at h
  have h1 := inf'_le (T i) (mem_univ j₀)
  have h2 := le_sup' (T i) (mem_univ (M i))
  have h3 := subtractivePrices_nonneg p (M i)
  exact ⟨h1.trans h, by linarith⟩

variable [DecidableRel G]

/-- The subtractive prices of the least credits. -/
theorem leastCredits_subtractivePrices (hk : 0 < k) (hM : IsMaxOpenMatching G T M) :
    (∀ j, 0 ≤ subtractivePrices (leastCredits G T M) j) ∧
    (∃ j₀, subtractivePrices (leastCredits G T M) j₀ = 0) ∧
    (∀ i j, G i j → T i j - subtractivePrices (leastCredits G T M) j ≤
      T i (M i) - subtractivePrices (leastCredits G T M) (M i)) :=
  ⟨subtractivePrices_nonneg _, exists_subtractivePrices_eq_zero hk _,
    fun _ _ hij => subtractivePrices_supported (leastCredits_supported hM) hij⟩

/-- On the complete graph, with row spreads at most `W`: the subtractive prices of the least
credits are at most `W`, and every buyer's best net value lies within her row's range. -/
theorem leastCredits_subtractivePrices_complete (hk : 0 < k) (hG : ∀ i j, G i j)
    (hM : IsMaxOpenMatching G T M) {W : ℝ} (hW : ∀ i j₁ j₂, |T i j₁ - T i j₂| ≤ W) :
    (∀ j, subtractivePrices (leastCredits G T M) j ≤ W) ∧
    (∀ i, univ.inf' ⟨i, mem_univ i⟩ (T i) ≤
        T i (M i) - subtractivePrices (leastCredits G T M) (M i) ∧
      T i (M i) - subtractivePrices (leastCredits G T M) (M i) ≤
        univ.sup' ⟨i, mem_univ i⟩ (T i)) :=
  ⟨subtractivePrices_le_of_spread hk hG (leastCredits_supported hM) hW,
    netValue_mem_row_range hk hG (leastCredits_supported hM)⟩

end Prices

/-! ## An exact-arithmetic algorithm for a maximum-weight matching

We first replace the missing edges by a large penalty, so that we may work on the complete
graph. We then bring in the rows one at a time. Rows that are not yet in are zero, so at the
start every matching is optimal, and in the end we have the penalized table. When one row
changes, a single rotation along the best cycle through the label of the changed row restores
optimality. We find this cycle with `k - 1` Bellman–Ford rounds on the residual digraph without
the arcs at that label, and remove repeated labels from the walk by erasing cycles. -/

section Algorithm

variable {k : ℕ}

/-- The first label maximizing `f`, scanning from `j₀` through `List.finRange k`. -/
def argmaxLabel (f : Fin k → ℝ) (j₀ : Fin k) : Fin k :=
  (List.finRange k).foldl (fun b j => if f b < f j then j else b) j₀

lemma foldl_argmax_spec (f : Fin k → ℝ) : ∀ (L : List (Fin k)) (b : Fin k),
    f b ≤ f (L.foldl (fun b j => if f b < f j then j else b) b) ∧
    ∀ j ∈ L, f j ≤ f (L.foldl (fun b j => if f b < f j then j else b) b)
  | [], b => by simp
  | j :: L, b => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := foldl_argmax_spec f L (if f b < f j then j else b)
    have hb : f b ≤ f (if f b < f j then j else b) := by split_ifs with h <;> linarith
    have hj : f j ≤ f (if f b < f j then j else b) := by
      split_ifs with h
      · exact le_rfl
      · exact not_lt.mp h
    refine ⟨hb.trans h1, fun j' hj' => ?_⟩
    rcases List.mem_cons.mp hj' with rfl | hj'
    · exact hj.trans h1
    · exact h2 j' hj'

lemma le_argmaxLabel (f : Fin k → ℝ) (j₀ j : Fin k) : f j ≤ f (argmaxLabel f j₀) :=
  (foldl_argmax_spec f _ j₀).2 j (List.mem_finRange j)

/-- The residual arcs that avoid the label `ℓ`. -/
def avoidArc (ℓ x y : Fin k) : Prop := x ≠ ℓ ∧ y ≠ ℓ

instance (ℓ : Fin k) : DecidableRel (avoidArc ℓ) :=
  fun x y => inferInstanceAs (Decidable (x ≠ ℓ ∧ y ≠ ℓ))

lemma not_mem_of_isChain_avoidArc {ℓ : Fin k} :
    ∀ (x : Fin k) (l : List (Fin k)), List.IsChain (avoidArc ℓ) (x :: l) → x ≠ ℓ →
      ℓ ∉ x :: l
  | x, [], _, hx => by simpa [eq_comm] using hx
  | x, y :: l, h, hx => by
    rw [List.isChain_cons_cons] at h
    have := not_mem_of_isChain_avoidArc y l h.2 h.1.2
    simp only [List.mem_cons, not_or] at this ⊢
    exact ⟨Ne.symm hx, this⟩

/-- The Bellman–Ford walks of a phase: from every label, the best walk that ends with an arc into
`ℓ` and otherwise avoids `ℓ`. -/
def matchingPhaseBF (T : Fin k → Fin k → ℝ) (M : Equiv.Perm (Fin k)) (ℓ : Fin k) :
    Fin k → ℝ × List (Fin k) :=
  bfIter (avoidArc ℓ) (arcLen T M) (fun x => arcLen T M x ℓ) (k - 1)

/-- One phase: buyer `s`'s row has just changed. We rotate along the best cycle through her label
`ℓ = M s`, if it beats the empty cycle. -/
def matchingPhase (T : Fin k → Fin k → ℝ) (s : Fin k) (M : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin k) :=
  let ℓ := M s
  let st := matchingPhaseBF T M ℓ
  let j := argmaxLabel (fun j => arcLen T M ℓ j + (st j).1) ℓ
  if j = ℓ then M else M.trans (List.formPerm (ℓ :: loopErase (st j).2))

/-- A permutation has maximum weight among all permutations. -/
def IsMaxPerm (T : Fin k → Fin k → ℝ) (M : Equiv.Perm (Fin k)) : Prop :=
  ∀ M', matchingWeight T M' ≤ matchingWeight T M

lemma isMaxOpenMatching_complete_iff (T : Fin k → Fin k → ℝ) (M : Equiv.Perm (Fin k)) :
    IsMaxOpenMatching (fun _ _ => True) T M ↔ IsMaxPerm T M :=
  ⟨fun h M' => h.2 M' fun _ => trivial, fun h => ⟨fun _ => trivial, fun M' _ => h M'⟩⟩

/-- A phase restores optimality after one row changes. -/
theorem matchingPhase_spec (Told T : Fin k → Fin k → ℝ) (s : Fin k)
    (hrow : ∀ i, i ≠ s → ∀ j, Told i j = T i j) (M : Equiv.Perm (Fin k))
    (hM : IsMaxPerm Told M) : IsMaxPerm T (matchingPhase T s M) := by
  set ℓ := M s with hℓ
  set A := arcLen T M with hAdef
  set c : Fin k → ℝ := fun x => A x ℓ with hc
  set st := matchingPhaseBF T M ℓ with hst
  set d : Fin k → ℝ := fun x => (st x).1 with hd
  -- No cycle avoiding `ℓ` is positive, since such cycles have the same length as before.
  have hnp : NoPosCycle (avoidArc ℓ) A := by
    have hold := ((isMaxOpenMatching_complete_iff Told M).mpr hM).noPosCycle
    intro x s' hnd hch
    have hmem : ℓ ∉ x :: s' ++ [x] := by
      have hx : x ≠ ℓ := by
        have := List.isChain_iff_getElem.mp hch 0 (by simp)
        simpa using this.1
      simpa using not_mem_of_isChain_avoidArc x (s' ++ [x]) (by simpa using hch) hx
    have heq : walkLen A (x :: s' ++ [x]) = walkLen (arcLen Told M) (x :: s' ++ [x]) := by
      refine walkVal_congr (fun x' y hx' => ?_) _ hmem
      have hi : M.symm x' ≠ s := by
        intro h; apply hx'; rw [hℓ, ← h, Equiv.apply_symm_apply]
      simp only [hAdef, arcLen, hrow _ hi]
    rw [heq]
    exact hold x s' hnd (hch.imp fun _ _ _ => trivial)
  have hbf := fun x => bfIter_isGreatest (R := avoidArc ℓ) (A := A) c hnp x
  -- The label `ℓ` has no outgoing arcs, so its entry is zero.
  have hdℓ : d ℓ = 0 := by
    obtain ⟨⟨l, -, hch, hval⟩, -⟩ := hbf ℓ
    cases l with
    | nil => simp only [hd, hst, matchingPhaseBF]; rw [hval]; simp [hc, hAdef, arcLen_self]
    | cons y l => exact absurd rfl (List.isChain_cons_cons.mp hch).1.1
  -- The entries form a potential for the arcs leaving labels other than `ℓ`.
  have hpot : ∀ x, x ≠ ℓ → ∀ y, A x y + d y ≤ d x := by
    intro x hx y
    by_cases hy : y = ℓ
    · subst hy
      have := (hbf x).2 [] (List.isChain_singleton x)
      simp only [walkVal_singleton] at this
      simp only [hdℓ, add_zero]; exact this
    · obtain ⟨⟨l, -, hch, hval⟩, -⟩ := hbf y
      have e1 : d y = walkVal A c (y :: l) := hval
      have e2 : walkVal A c (x :: y :: l) ≤ d x :=
        (hbf x).2 (y :: l) (List.isChain_cons_cons.mpr ⟨⟨hx, hy⟩, hch⟩)
      rw [walkVal_cons_cons] at e2
      rw [e1]; exact e2
  -- Every rotation gains at most the best cycle through `ℓ`.
  set f : Fin k → ℝ := fun j => A ℓ j + d j with hf
  set jstar := argmaxLabel f ℓ with hjstar
  have hupper : ∀ σ : Equiv.Perm (Fin k), ∑ v, A v (σ v) ≤ f jstar := by
    intro σ
    have h1 : ∑ v, A v (σ v) ≤
        ∑ v, ((d v - d (σ v)) + if v = ℓ then A ℓ (σ ℓ) + d (σ ℓ) - d ℓ else 0) := by
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases hv : v = ℓ
      · subst hv; simp only [ite_true]; linarith
      · simp only [hv, ite_false, add_zero]; have := hpot v hv (σ v); linarith
    have h2 : ∑ v, (d v - d (σ v)) = 0 := by
      rw [Finset.sum_sub_distrib, Equiv.sum_comp σ d, sub_self]
    rw [Finset.sum_add_distrib, h2, Finset.sum_ite_eq' univ ℓ] at h1
    simp only [mem_univ, ite_true, hdℓ] at h1
    have h3 := le_argmaxLabel f ℓ (σ ℓ)
    simp only [hf] at h3 ⊢
    linarith
  -- The phase achieves the best cycle.
  have hachieve : matchingWeight T M + f jstar ≤ matchingWeight T (matchingPhase T s M) := by
    have hphase : matchingPhase T s M = if jstar = ℓ then M else
        M.trans (List.formPerm (ℓ :: loopErase (st jstar).2)) := rfl
    rw [hphase]
    split_ifs with hj
    · rw [hj]; simp only [hf, arcLen_self, hdℓ, hAdef]; linarith
    · obtain ⟨⟨l, hwalk, hch, hval⟩, -⟩ := hbf jstar
      obtain ⟨hch', hval'⟩ := loopErase_spec c hnp (jstar :: l) hch
      obtain ⟨l', hl'⟩ := loopErase_cons_head jstar l
      have hnd := loopErase_nodup (jstar :: l)
      rw [hl'] at hch' hval' hnd
      have hnotin := not_mem_of_isChain_avoidArc jstar l' hch' hj
      have hnd' : (ℓ :: jstar :: l').Nodup := List.nodup_cons.mpr ⟨hnotin, hnd⟩
      have hw : (st jstar).2 = jstar :: l := hwalk
      rw [hw, hl', matchingWeight_trans, sum_formPerm_eq_walkLen _ (arcLen_self T M) ℓ _ hnd']
      have hcyc : walkLen (arcLen T M) (ℓ :: (jstar :: l') ++ [ℓ]) =
          A ℓ jstar + walkVal A c (jstar :: l') := by
        rw [List.cons_append, List.cons_append, walkLen_cons_cons, ← List.cons_append,
          walkLen_append_singleton]
      rw [hcyc]
      have : d jstar = walkVal A c (jstar :: l) := hval
      simp only [hf]
      linarith
  intro M'
  have hM' : M' = M.trans (M.symm.trans M') := by ext i; simp
  rw [hM', matchingWeight_trans]
  have := hupper (M.symm.trans M')
  linarith

/-- The table with only the rows `i < s` brought in. -/
def matchingPhaseTable (T : Fin k → Fin k → ℝ) (s : ℕ) : Fin k → Fin k → ℝ :=
  fun i j => if (i : ℕ) < s then T i j else 0

/-- Bring in the rows `0, 1, …, s - 1` one phase at a time, starting from the identity. -/
def runMatchingPhases (T : Fin k → Fin k → ℝ) : ℕ → Equiv.Perm (Fin k)
  | 0 => 1
  | s + 1 =>
    if h : s < k then
      matchingPhase (matchingPhaseTable T (s + 1)) ⟨s, h⟩ (runMatchingPhases T s)
    else runMatchingPhases T s

theorem runMatchingPhases_spec (T : Fin k → Fin k → ℝ) :
    ∀ s, s ≤ k → IsMaxPerm (matchingPhaseTable T s) (runMatchingPhases T s)
  | 0, _ => fun M' => by simp [matchingWeight, matchingPhaseTable]
  | s + 1, hs => by
    have h : s < k := by omega
    simp only [runMatchingPhases, h, dite_true]
    refine matchingPhase_spec (matchingPhaseTable T s) _ ⟨s, h⟩ (fun i hi j => ?_) _
      (runMatchingPhases_spec T s (by omega))
    have hi' : (i : ℕ) ≠ s := fun h' => hi (Fin.ext h')
    simp only [matchingPhaseTable]
    by_cases h1 : (i : ℕ) < s
    · simp [h1, show (i : ℕ) < s + 1 by omega]
    · simp [h1, show ¬ (i : ℕ) < s + 1 by omega]

/-- A penalty below every open matching's weight, minus every matching's weight. -/
def penaltyBound (T : Fin k → Fin k → ℝ) : ℝ := 2 * ∑ i, ∑ j, |T i j| + 1

/-- The table with the missing edges penalized. -/
def penalizedTable (G : Fin k → Fin k → Prop) [DecidableRel G] (T : Fin k → Fin k → ℝ) :
    Fin k → Fin k → ℝ :=
  fun i j => if G i j then T i j else -penaltyBound T

/-- The maximum-weight matching algorithm: penalize the missing edges and bring in all rows. -/
def maxWeightMatching (G : Fin k → Fin k → Prop) [DecidableRel G]
    (T : Fin k → Fin k → ℝ) :
    Equiv.Perm (Fin k) :=
  runMatchingPhases (penalizedTable G T) k

variable {G : Fin k → Fin k → Prop} [DecidableRel G] {T : Fin k → Fin k → ℝ}

/-- A maximum-weight matching of the penalized table is a maximum-weight open matching, provided
that some open matching exists. -/
theorem isMaxOpenMatching_of_penalized (h : ∃ M₀, IsOpenMatching G M₀)
    {M : Equiv.Perm (Fin k)}
    (hM : IsMaxPerm (penalizedTable G T) M) : IsMaxOpenMatching G T M := by
  obtain ⟨M₀, hM₀⟩ := h
  set S := ∑ i, ∑ j, |T i j| with hS
  have hopen : ∀ M', IsOpenMatching G M' →
      matchingWeight (penalizedTable G T) M' = matchingWeight T M' := by
    intro M' hM'
    simp only [matchingWeight, penalizedTable]
    exact Finset.sum_congr rfl fun i _ => by simp [hM' i]
  have habs : ∀ M' : Equiv.Perm (Fin k), ∑ i, |T i (M' i)| ≤ S :=
    fun M' => Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun j => |T i j|) (fun j _ => abs_nonneg _) (mem_univ (M' i))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hlow : -S ≤ matchingWeight T M₀ := by
    have := habs M₀
    have : -∑ i, |T i (M₀ i)| ≤ ∑ i, T i (M₀ i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ => neg_abs_le _
    unfold matchingWeight; linarith
  have hMopen : IsOpenMatching G M := by
    by_contra hcon
    simp only [IsOpenMatching, not_forall] at hcon
    obtain ⟨i₀, hi₀⟩ := hcon
    have hle : ∀ i j, penalizedTable G T i j ≤ |T i j| := by
      intro i j
      simp only [penalizedTable]
      split_ifs
      · exact le_abs_self _
      · have := abs_nonneg (T i j); unfold penaltyBound; linarith
    have hsplit := Finset.add_sum_erase univ (fun i => penalizedTable G T i (M i)) (mem_univ i₀)
    have h1 : penalizedTable G T i₀ (M i₀) = -penaltyBound T := by simp [penalizedTable, hi₀]
    have h2 : ∑ i ∈ univ.erase i₀, penalizedTable G T i (M i) ≤ ∑ i, |T i (M i)| :=
      (Finset.sum_le_sum fun i _ => hle i (M i)).trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)
    have h3 := hM M₀
    rw [hopen M₀ hM₀] at h3
    have h4 := habs M
    simp only [matchingWeight] at h3 hsplit
    rw [h1] at hsplit
    simp only [penaltyBound] at hsplit
    unfold matchingWeight at hlow
    linarith
  refine ⟨hMopen, fun M' hM' => ?_⟩
  rw [← hopen M' hM', ← hopen M hMopen]
  exact hM M'

/-- The algorithm returns a maximum-weight open matching whenever an open matching exists. -/
theorem maxWeightMatching_spec (h : ∃ M₀, IsOpenMatching G M₀) :
    IsMaxOpenMatching G T (maxWeightMatching G T) := by
  apply isMaxOpenMatching_of_penalized h
  have := runMatchingPhases_spec (penalizedTable G T) k le_rfl
  have hT : matchingPhaseTable (penalizedTable G T) k = penalizedTable G T := by
    funext i j; simp [matchingPhaseTable, i.2]
  rwa [hT] at this

end Algorithm

/-! ## Counting the steps of the algorithm

We count one step for each exact real operation or comparison (a relaxation takes an arc length,
an addition and a comparison), one step for each list cell that loop erasure scans, and one step
for each label moved by a rotation (with the matching stored as an array). Each counted function
below runs the same loops as its plain version and also adds up these steps. -/

section Steps

/-- A left fold whose step also reports how many elementary steps it took. -/
def foldlSteps {α β : Type*} (f : β → α → β × ℕ) : β × ℕ → List α → β × ℕ
  | acc, [] => acc
  | acc, a :: l => foldlSteps f ((f acc.1 a).1, acc.2 + (f acc.1 a).2) l

lemma foldlSteps_fst {α β : Type*} (f : β → α → β × ℕ) :
    ∀ (l : List α) (acc : β × ℕ),
      (foldlSteps f acc l).1 = l.foldl (fun b a => (f b a).1) acc.1
  | [], _ => rfl
  | a :: l, acc => by simp only [foldlSteps, List.foldl_cons]; exact foldlSteps_fst f l _

lemma foldlSteps_snd_le {α β : Type*} (f : β → α → β × ℕ) {w : ℕ}
    (hf : ∀ b a, (f b a).2 ≤ w) :
    ∀ (l : List α) (acc : β × ℕ), (foldlSteps f acc l).2 ≤ acc.2 + w * l.length
  | [], _ => by simp [foldlSteps]
  | a :: l, acc => by
    simp only [foldlSteps]
    have := foldlSteps_snd_le f hf l ((f acc.1 a).1, acc.2 + (f acc.1 a).2)
    have := hf acc.1 a
    simp only [List.length_cons] at *
    nlinarith

variable {k : ℕ} (R : Fin k → Fin k → Prop) [DecidableRel R] (A : Fin k → Fin k → ℝ)
  (c : Fin k → ℝ)

/-- A Bellman–Ford round with its step count: three steps per relaxation. -/
def bfStepC (st : Fin k → ℝ × List (Fin k)) : (Fin k → ℝ × List (Fin k)) × ℕ :=
  (fun x => (foldlSteps (fun acc y => (relaxStep R A st x acc y, 3)) (st x, 0) (List.finRange k)).1,
    ∑ x, (foldlSteps (fun acc y => (relaxStep R A st x acc y, 3)) (st x, 0) (List.finRange k)).2)

/-- `n` Bellman–Ford rounds with their step count: one step for each terminal reward. -/
def bfIterC : ℕ → (Fin k → ℝ × List (Fin k)) × ℕ
  | 0 => (fun x => (c x, [x]), k)
  | n + 1 => ((bfStepC R A (bfIterC n).1).1, (bfIterC n).2 + (bfStepC R A (bfIterC n).1).2)

lemma bfIterC_fst : ∀ n, (bfIterC R A c n).1 = bfIter R A c n
  | 0 => rfl
  | n + 1 => by
    simp only [bfIterC, bfStepC, bfIterC_fst n]
    funext x
    rw [foldlSteps_fst]
    rfl

lemma bfIterC_snd_le : ∀ n, (bfIterC R A c n).2 ≤ k + n * (3 * k * k)
  | 0 => by simp [bfIterC]
  | n + 1 => by
    simp only [bfIterC, bfStepC]
    have h1 := bfIterC_snd_le n
    have h2 : ∑ x, (foldlSteps (fun acc y => (relaxStep R A (bfIterC R A c n).1 x acc y, 3))
        ((bfIterC R A c n).1 x, 0) (List.finRange k)).2 ≤ ∑ _x : Fin k, 3 * k :=
      Finset.sum_le_sum fun x _ => by
        have := foldlSteps_snd_le (fun acc y => (relaxStep R A (bfIterC R A c n).1 x acc y, 3))
          (w := 3) (fun _ _ => le_rfl) (List.finRange k) ((bfIterC R A c n).1 x, 0)
        simpa using this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
    nlinarith

/-- The best-cycle scan with its step count: two steps for each value and one comparison. -/
def argmaxLabelC (f : Fin k → ℝ) (j₀ : Fin k) : Fin k × ℕ :=
  foldlSteps (fun b j => (if f b < f j then j else b, 5)) (j₀, 0) (List.finRange k)

lemma argmaxLabelC_fst (f : Fin k → ℝ) (j₀ : Fin k) :
    (argmaxLabelC f j₀).1 = argmaxLabel f j₀ := by
  rw [argmaxLabelC, foldlSteps_fst]; rfl

lemma argmaxLabelC_snd_le (f : Fin k → ℝ) (j₀ : Fin k) :
    (argmaxLabelC f j₀).2 ≤ 5 * k := by
  have := foldlSteps_snd_le (fun b j => (if f b < f j then j else b, 5)) (w := 5)
    (fun _ _ => le_rfl)
    (List.finRange k) (j₀, 0)
  simpa [argmaxLabelC] using this

end Steps

section LoopEraseSteps

variable {V : Type*} [DecidableEq V]

lemma cutAt_length_le (x : V) : ∀ r : List V, (cutAt x r).length ≤ r.length
  | [] => le_rfl
  | y :: l => by
    unfold cutAt; split_ifs
    · exact le_rfl
    · exact (cutAt_length_le x l).trans (Nat.le_succ _)

lemma loopErase_length_le : ∀ l : List V, (loopErase l).length ≤ l.length
  | [] => le_rfl
  | x :: l => by
    have ih := loopErase_length_le l
    unfold loopErase; split_ifs with h
    · obtain ⟨s, t, h1, h2⟩ := cutAt_spec x _ h
      have : (cutAt x (loopErase l)).length ≤ (loopErase l).length := cutAt_length_le x _
      simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega

/-- Loop erasure with its step count: one step per vertex, and a scan of the erased rest for the
membership test and for the cut. -/
def loopEraseC : List V → List V × ℕ
  | [] => ([], 0)
  | x :: l =>
    if x ∈ (loopEraseC l).1 then
      (cutAt x (loopEraseC l).1, (loopEraseC l).2 + 2 * (loopEraseC l).1.length + 1)
    else (x :: (loopEraseC l).1, (loopEraseC l).2 + (loopEraseC l).1.length + 1)

lemma loopEraseC_fst : ∀ l : List V, (loopEraseC l).1 = loopErase l
  | [] => rfl
  | x :: l => by
    have ih := loopEraseC_fst l
    simp only [loopEraseC, ih, loopErase]
    split_ifs <;> rfl

lemma loopEraseC_snd_le : ∀ l : List V, (loopEraseC l).2 ≤ 3 * l.length * l.length
  | [] => le_rfl
  | x :: l => by
    have ih := loopEraseC_snd_le l
    have hlen : (loopEraseC l).1.length ≤ l.length := by
      rw [loopEraseC_fst]; exact loopErase_length_le l
    simp only [loopEraseC, List.length_cons]
    split_ifs <;> nlinarith

end LoopEraseSteps

section AlgorithmSteps

variable {k : ℕ}

/-- A phase with its step count. -/
def matchingPhaseC (T : Fin k → Fin k → ℝ) (s : Fin k) (M : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin k) × ℕ :=
  let ℓ := M s
  let st := bfIterC (avoidArc ℓ) (arcLen T M) (fun x => arcLen T M x ℓ) (k - 1)
  let jc := argmaxLabelC (fun j => arcLen T M ℓ j + (st.1 j).1) ℓ
  if jc.1 = ℓ then (M, st.2 + jc.2)
  else
    let le := loopEraseC (st.1 jc.1).2
    (M.trans (List.formPerm (ℓ :: le.1)), st.2 + jc.2 + le.2 + (le.1.length + 1))

lemma matchingPhaseC_fst (T : Fin k → Fin k → ℝ) (s : Fin k) (M : Equiv.Perm (Fin k)) :
    (matchingPhaseC T s M).1 = matchingPhase T s M := by
  simp only [matchingPhaseC, matchingPhase, matchingPhaseBF, bfIterC_fst, argmaxLabelC_fst]
  split_ifs with h <;> simp [h, loopEraseC_fst]

/-- The walks of a phase have at most `k` labels. -/
lemma matchingPhaseBF_length_le (T : Fin k → Fin k → ℝ) (M : Equiv.Perm (Fin k))
    (ℓ j : Fin k) :
    (matchingPhaseBF T M ℓ j).2.length ≤ k := by
  obtain ⟨l, h1, -, h3, -⟩ := bfIter_good (R := avoidArc ℓ) (A := arcLen T M)
    (fun x => arcLen T M x ℓ) (k - 1) j
  rw [matchingPhaseBF, h1, List.length_cons]
  have := j.2
  omega

/-- The steps of one phase. -/
def matchingPhaseStepBound (k : ℕ) : ℕ :=
  k + (k - 1) * (3 * k * k) + 5 * k + 3 * k * k + (k + 1)

lemma matchingPhaseC_snd_le (T : Fin k → Fin k → ℝ) (s : Fin k) (M : Equiv.Perm (Fin k)) :
    (matchingPhaseC T s M).2 ≤ matchingPhaseStepBound k := by
  have h1 := bfIterC_snd_le (avoidArc (M s)) (arcLen T M) (fun x => arcLen T M x (M s)) (k - 1)
  have h2 := argmaxLabelC_snd_le (fun j => arcLen T M (M s) j +
    ((bfIterC (avoidArc (M s)) (arcLen T M) (fun x => arcLen T M x (M s)) (k - 1)).1 j).1) (M s)
  simp only [matchingPhaseC, matchingPhaseStepBound]
  split_ifs
  · omega
  · set j := (argmaxLabelC (fun j => arcLen T M (M s) j +
      ((bfIterC (avoidArc (M s)) (arcLen T M) (fun x => arcLen T M x (M s)) (k - 1)).1 j).1)
      (M s)).1
    have hw : ((bfIterC (avoidArc (M s)) (arcLen T M) (fun x => arcLen T M x (M s))
        (k - 1)).1 j).2.length ≤ k := by
      rw [bfIterC_fst]; exact matchingPhaseBF_length_le T M (M s) j
    set w := ((bfIterC (avoidArc (M s)) (arcLen T M) (fun x => arcLen T M x (M s))
        (k - 1)).1 j).2
    have h3 := loopEraseC_snd_le w
    have h4 : (loopEraseC w).1.length ≤ k := by
      rw [loopEraseC_fst]; exact (loopErase_length_le w).trans hw
    have h5 : 3 * w.length * w.length ≤ 3 * k * k := by
      have := Nat.mul_le_mul hw hw; nlinarith
    omega

/-- `runMatchingPhases` with its step count. -/
def runMatchingPhasesC (T : Fin k → Fin k → ℝ) : ℕ → Equiv.Perm (Fin k) × ℕ
  | 0 => (1, 0)
  | s + 1 =>
    if h : s < k then
      ((matchingPhaseC (matchingPhaseTable T (s + 1)) ⟨s, h⟩ (runMatchingPhasesC T s).1).1,
        (runMatchingPhasesC T s).2 +
          (matchingPhaseC (matchingPhaseTable T (s + 1)) ⟨s, h⟩ (runMatchingPhasesC T s).1).2)
    else runMatchingPhasesC T s

lemma runMatchingPhasesC_fst (T : Fin k → Fin k → ℝ) :
    ∀ s, (runMatchingPhasesC T s).1 = runMatchingPhases T s
  | 0 => rfl
  | s + 1 => by
    simp only [runMatchingPhasesC, runMatchingPhases]
    split_ifs
    · rw [matchingPhaseC_fst, runMatchingPhasesC_fst T s]
    · exact runMatchingPhasesC_fst T s

lemma runMatchingPhasesC_snd_le (T : Fin k → Fin k → ℝ) :
    ∀ s, (runMatchingPhasesC T s).2 ≤ s * matchingPhaseStepBound k
  | 0 => by simp [runMatchingPhasesC]
  | s + 1 => by
    have ih := runMatchingPhasesC_snd_le T s
    simp only [runMatchingPhasesC]
    split_ifs
    · have := matchingPhaseC_snd_le (matchingPhaseTable T (s + 1)) ⟨s, by omega⟩
        (runMatchingPhasesC T s).1
      nlinarith
    · nlinarith

variable (G : Fin k → Fin k → Prop) [DecidableRel G] (T : Fin k → Fin k → ℝ)

/-- The algorithm with its step count: computing the penalty takes an absolute value and an
addition per entry, and two more operations. -/
def maxWeightMatchingC : Equiv.Perm (Fin k) × ℕ :=
  ((runMatchingPhasesC (penalizedTable G T) k).1,
    2 * k * k + 2 + (runMatchingPhasesC (penalizedTable G T) k).2)

lemma maxWeightMatchingC_fst : (maxWeightMatchingC G T).1 = maxWeightMatching G T :=
  runMatchingPhasesC_fst _ k

/-- The algorithm takes `O(k⁴)` steps. -/
theorem maxWeightMatchingC_snd_le : (maxWeightMatchingC G T).2 ≤ 4 * (k + 1) ^ 4 := by
  have h := runMatchingPhasesC_snd_le (penalizedTable G T) k
  simp only [maxWeightMatchingC]
  have hb : k * matchingPhaseStepBound k ≤ 3 * k ^ 4 + 3 * k ^ 3 + 7 * k ^ 2 + k := by
    unfold matchingPhaseStepBound
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring_nf; nlinarith
  nlinarith

/-- The maximum-weight matching algorithm: when some open matching exists, it returns a
maximum-weight open matching after at most `4 (k + 1)⁴` steps. -/
theorem maxWeightMatching_correct_and_steps (h : ∃ M₀, IsOpenMatching G M₀) :
    IsMaxOpenMatching G T (maxWeightMatchingC G T).1 ∧
      (maxWeightMatchingC G T).2 ≤ 4 * (k + 1) ^ 4 := by
  rw [maxWeightMatchingC_fst]
  exact ⟨maxWeightMatching_spec h, maxWeightMatchingC_snd_le G T⟩

end AlgorithmSteps

end

end LeanAlmostCubic.Section1
