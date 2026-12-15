import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Appendix I, Lemma I.1: Balancing Ordered Columns (Hobby–Rice)

This module formalizes **Lemma I.1 (`res:I.1`: Balancing ordered columns)** from Appendix I
(p. 69, lines 3323–3366) of *Optimal Query Complexity of Exact Envy-Free Cake Cutting*,
together with corollaries used in Lemma A.6 (`res:A.6`: Rounding on a private grid).

Following the parity proof in Appendix I on the piecewise-flat octahedral (`ℓ¹`) unit sphere
`Σ^d = { x : Fin (d + 1) → ℝ | ∑ k, |x k| = 1 }`:
1. We establish the combinatorial facet-parity lemma for signed coordinate labels on a `j`-simplex
   with no opposite label pair.
2. Using `K`-fold barycentric subdivision of the orthant faces of the hemispheres `H_0, ..., H_d`
   on `Σ^d`, we prove the `ℓ¹`-sphere Borsuk–Ulam theorem (`borsuk_ulam_l1Sphere`).
3. Cutting `[0, m]` at cumulative lengths `m |x_0|, ..., m |x_d|` and integrating the coordinate
   signs over each unit cell `[j, j + 1]`, a zero of the resulting continuous odd map yields a
   balancing vector `z ∈ [-1, 1]^m` with `A z = 0` and at most `d` marked cells (`⌊t_k⌋` for each
   interior dividing point `0 < t_k < m`), on whose unmarked runs `z` has constant value `+1` or `-1`.
-/

namespace LeanCubic.AppendixI

open scoped BigOperators
open Classical

/-! ### Part 1: Alternating Signed Labels and Simplex Facet Parity -/

/-- A signed coordinate label `(idx, sign)` in `{0, ..., d - 1} × {false, true}`. -/
abbrev SignedLabel (d : ℕ) := Fin d × Bool

/-- Flip the sign of a `SignedLabel` while keeping its coordinate index. -/
def negLabel {d : ℕ} (l : SignedLabel d) : SignedLabel d :=
  (l.1, !l.2)

/-- Alternating Boolean sign pattern starting with `b` at position `0`. -/
def altPattern (b : Bool) (r : ℕ) : Bool :=
  if r % 2 = 1 then !b else b

@[simp]
private lemma altPattern_zero (b : Bool) : altPattern b 0 = b := rfl

private lemma altPattern_succ (b : Bool) (r : ℕ) :
    altPattern b (r + 1) = altPattern (!b) r := by
  simp only [altPattern]
  by_cases h : r % 2 = 1
  · have h' : (r + 1) % 2 ≠ 1 := by omega
    simp [h, h']
  · have h' : (r + 1) % 2 = 1 := by omega
    cases b <;> simp [h, h']

private lemma not_altPattern (b : Bool) (r : ℕ) :
    (!altPattern b r) = altPattern (!b) r := by
  simp only [altPattern]
  split_ifs <;> cases b <;> rfl

private lemma altPattern_adj_ne (b : Bool) (r : ℕ) :
    altPattern b r ≠ altPattern b (r + 1) := by
  rw [altPattern_succ]
  simp only [altPattern]
  split_ifs <;> cases b <;> decide

/-- A `k`-tuple of signed labels is alternating with starting sign `b` if its coordinate indices
are pairwise distinct and, after sorting by strictly increasing index, the signs follow
`altPattern b`. -/
def IsAltSign {d k : ℕ} (b : Bool) (L : Fin k → SignedLabel d) : Prop :=
  ∃ π : Equiv.Perm (Fin k),
    StrictMono (fun r : Fin k => (L (π r)).1) ∧
    ∀ r : Fin k, (L (π r)).2 = altPattern b r.val

/-- A `k`-tuple of signed labels is alternating if its sorted labels alternate in sign (starting
either positively or negatively). -/
def IsAlt {d k : ℕ} (L : Fin k → SignedLabel d) : Prop :=
  IsAltSign true L ∨ IsAltSign false L

/-- A tuple of signed labels has no opposite pair if equal coordinate indices always carry equal
signs. -/
def NoOpposite {d k : ℕ} (L : Fin k → SignedLabel d) : Prop :=
  ∀ p q : Fin k, (L p).1 = (L q).1 → (L p).2 = (L q).2

private lemma strictMono_fin_le_self {k : ℕ} {f : Fin k → Fin k} (hf : StrictMono f) :
    ∀ r : Fin k, r ≤ f r := by
  intro ⟨n, hn⟩
  induction n with
  | zero => exact Fin.mk_le_mk.mpr (Nat.zero_le _)
  | succ n ih =>
    have hlt : f ⟨n, Nat.lt_of_succ_lt hn⟩ < f ⟨n + 1, hn⟩ :=
      hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
    have hle : ⟨n, Nat.lt_of_succ_lt hn⟩ ≤ f ⟨n, Nat.lt_of_succ_lt hn⟩ := ih _
    exact Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt hle hlt))

private lemma perm_eq_refl_of_strictMono {k : ℕ} {π : Equiv.Perm (Fin k)} (hπ : StrictMono π) :
    ∀ r : Fin k, π r = r := by
  have hsymm : StrictMono π.symm := by
    intro a b hab
    by_contra hnot
    push Not at hnot
    have := hπ.monotone hnot
    simp only [Equiv.apply_symm_apply] at this
    exact not_lt_of_ge this hab
  intro r
  exact le_antisymm (by simpa using strictMono_fin_le_self hsymm (π r))
    (strictMono_fin_le_self hπ r)

private lemma isAltSign_comp_perm {d k : ℕ} (b : Bool) (L : Fin k → SignedLabel d)
    (ρ : Equiv.Perm (Fin k)) :
    IsAltSign b (L ∘ ρ) ↔ IsAltSign b L := by
  constructor
  · rintro ⟨π, hmono, hsgn⟩
    exact ⟨ρ * π, hmono, hsgn⟩
  · rintro ⟨π, hmono, hsgn⟩
    refine ⟨ρ.symm * π, ?_, ?_⟩
    · simpa [Equiv.Perm.mul_apply] using hmono
    · intro r
      simpa [Equiv.Perm.mul_apply] using hsgn r

private lemma isAlt_comp_perm {d k : ℕ} (L : Fin k → SignedLabel d) (ρ : Equiv.Perm (Fin k)) :
    IsAlt (L ∘ ρ) ↔ IsAlt L := by
  simp only [IsAlt, isAltSign_comp_perm]

private lemma isAltSign_of_strictMono {d k : ℕ} {b : Bool} {L : Fin k → SignedLabel d}
    (hmono : StrictMono (fun r : Fin k => (L r).1)) :
    IsAltSign b L ↔ ∀ r : Fin k, (L r).2 = altPattern b r.val := by
  constructor
  · rintro ⟨π, hπ_mono, hsgn⟩
    have hπ_sm : StrictMono π := by
      intro a b hab
      by_contra hnot
      push Not at hnot
      exact not_lt_of_ge (hmono.monotone hnot) (hπ_mono hab)
    have hid := perm_eq_refl_of_strictMono hπ_sm
    intro r
    simpa [hid r] using hsgn r
  · intro hsgn
    exact ⟨Equiv.refl (Fin k), hmono, hsgn⟩

private lemma not_isAltSign_true_and_false {d k : ℕ} (hk : 0 < k) (L : Fin k → SignedLabel d) :
    ¬ (IsAltSign true L ∧ IsAltSign false L) := by
  rintro ⟨⟨π₁, h₁_mono, h₁_sgn⟩, ⟨π₂, h₂_mono, h₂_sgn⟩⟩
  have hρ_sm : StrictMono (π₁.symm * π₂) := by
    intro a b hab
    by_contra hnot
    push Not at hnot
    have hle := h₁_mono.monotone hnot
    simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] at hle
    exact not_lt_of_ge hle (h₂_mono hab)
  have hid := perm_eq_refl_of_strictMono hρ_sm ⟨0, hk⟩
  have heq : π₂ ⟨0, hk⟩ = π₁ ⟨0, hk⟩ := by
    have := congrArg π₁ hid
    simpa [Equiv.Perm.mul_apply] using this
  have ht := h₁_sgn ⟨0, hk⟩
  have hf := h₂_sgn ⟨0, hk⟩
  rw [heq] at hf
  rw [ht] at hf
  exact Bool.noConfusion hf

private lemma isAltSign_negLabel {d k : ℕ} (b : Bool) (L : Fin k → SignedLabel d) :
    IsAltSign b (negLabel ∘ L) ↔ IsAltSign (!b) L := by
  constructor
  · rintro ⟨π, hmono, hsgn⟩
    refine ⟨π, hmono, fun r => ?_⟩
    have h := congrArg Bool.not (hsgn r)
    simp only [Function.comp_apply, negLabel, Bool.not_not] at h
    rw [h, not_altPattern]
  · rintro ⟨π, hmono, hsgn⟩
    refine ⟨π, hmono, fun r => ?_⟩
    simp only [Function.comp_apply, negLabel, hsgn r, not_altPattern, Bool.not_not]

/-- Equivalence `Fin n ≃ { y : Fin (n + 1) // y ≠ t }` given by `t.succAbove`. -/
private noncomputable def succAboveSubtypeEquiv {n : ℕ} (t : Fin (n + 1)) :
    Fin n ≃ { y : Fin (n + 1) // y ≠ t } :=
  Equiv.ofBijective (fun u => ⟨t.succAbove u, Fin.succAbove_ne t u⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => Fin.succAbove_right_injective (Subtype.ext_iff.mp h), by simp⟩)

/-- Given `π : Perm (Fin (n + 1))` and `t' : Fin (n + 1)`, the induced permutation `ρ : Perm (Fin n)`
satisfying `(π t').succAbove (ρ u) = π (t'.succAbove u)`. -/
private noncomputable def succAboveConj {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (t' : Fin (n + 1)) :
    Equiv.Perm (Fin n) :=
  let mid : { x : Fin (n + 1) // x ≠ t' } ≃ { y : Fin (n + 1) // y ≠ π t' } :=
    { toFun := fun x => ⟨π x.1, π.injective.ne x.2⟩
      invFun := fun y => ⟨π.symm y.1, fun h => y.2 (by simpa using congrArg π h)⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp }
  (succAboveSubtypeEquiv t').trans (mid.trans (succAboveSubtypeEquiv (π t')).symm)

private lemma succAboveConj_spec {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (t' : Fin (n + 1))
    (u : Fin n) :
    (π t').succAbove (succAboveConj π t' u) = π (t'.succAbove u) := by
  change ((succAboveSubtypeEquiv (π t')) (succAboveConj π t' u)).1 = π (t'.succAbove u)
  simp [succAboveConj, succAboveSubtypeEquiv]

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

/-- Any sum in `ZMod 2` over a `Fintype` invariant under a fixed-point-free involution is `0`. -/
private lemma sum_zmod2_eq_zero_of_involution {α : Type*} [Fintype α]
    (f : α → ZMod 2) (τ : α → α)
    (h_inv : ∀ a, τ (τ a) = a)
    (h_ne : ∀ a, τ a ≠ a)
    (h_eq : ∀ a, f (τ a) = f a) :
    ∑ a : α, f a = 0 := by
  suffices ∀ s : Finset α, (∀ a ∈ s, τ a ∈ s) → ∑ a ∈ s, f a = 0 from
    this Finset.univ (fun _ _ => Finset.mem_univ _)
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hstab
    by_cases hne : s.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hne
      have hτa₀ : τ a₀ ∈ s.erase a₀ :=
        Finset.mem_erase.mpr ⟨h_ne a₀, hstab a₀ ha₀⟩
      let s' := (s.erase a₀).erase (τ a₀)
      have hsub : s' ⊂ s :=
        (Finset.erase_ssubset hτa₀).trans (Finset.erase_ssubset ha₀)
      have hstab' : ∀ b ∈ s', τ b ∈ s' := by
        intro b hb
        have hb1 := Finset.mem_erase.mp hb
        have hb2 := Finset.mem_erase.mp hb1.2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hstab b hb2.2⟩⟩
        · intro h
          exact hb2.1 (by simpa [h_inv] using congrArg τ h)
        · intro h
          exact hb1.1 (by simpa [h_inv] using congrArg τ h)
      rw [← Finset.add_sum_erase s f ha₀, ← Finset.add_sum_erase (s.erase a₀) f hτa₀,
        ← add_assoc, h_eq a₀, zmod2_add_self, zero_add]
      exact ih s' hsub hstab'
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]

private lemma sum_zmod2_pair_eq_zero {α : Type*} [Fintype α] {P : α → Prop} {p q : α}
    (hpq : p ≠ q) (hiff : P p ↔ P q) (hother : ∀ a : α, a ≠ p → a ≠ q → ¬ P a) :
    ∑ a : α, (if P a then (1 : ZMod 2) else 0) = 0 := by
  have hsub : ∑ a : α, (if P a then (1 : ZMod 2) else 0) =
      ∑ a ∈ ({p, q} : Finset α), (if P a then (1 : ZMod 2) else 0) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro a _ hnotmem
    have hap : a ≠ p := fun h => hnotmem (by simp [h])
    have haq : a ≠ q := fun h => hnotmem (by simp [h])
    simp [hother a hap haq]
  rw [hsub, Finset.sum_pair hpq]
  by_cases hp : P p
  · have hq : P q := hiff.mp hp
    simp [hp, hq, zmod2_add_self]
  · have hq : ¬ P q := fun h => hp (hiff.mpr h)
    simp [hp, hq]

private lemma parity_sorted_case {d j : ℕ} (hj : 1 ≤ j) (L : Fin (j + 1) → SignedLabel d)
    (hmono : StrictMono (fun r : Fin (j + 1) => (L r).1)) :
    ∑ t : Fin (j + 1), (if IsAltSign true (L ∘ t.succAbove) then (1 : ZMod 2) else 0) =
      if IsAlt L then 1 else 0 := by
  have hdel_iff : ∀ t : Fin (j + 1),
      IsAltSign true (L ∘ t.succAbove) ↔
        ∀ u : Fin j, (L (t.succAbove u)).2 = altPattern true u.val := by
    intro t
    exact isAltSign_of_strictMono (hmono.comp (Fin.strictMono_succAbove t))
  by_cases hadj : ∃ r₀ : Fin j, (L r₀.castSucc).2 = (L r₀.succ).2
  · obtain ⟨r₀, hr₀⟩ := hadj
    have hnotAlt : ¬ IsAlt L := by
      rintro (ht | hf)
      · rw [isAltSign_of_strictMono hmono] at ht
        have h1 := ht r₀.castSucc
        have h2 := ht r₀.succ
        rw [← hr₀, h1] at h2
        exact altPattern_adj_ne true r₀.val (by simpa using h2)
      · rw [isAltSign_of_strictMono hmono] at hf
        have h1 := hf r₀.castSucc
        have h2 := hf r₀.succ
        rw [← hr₀, h1] at h2
        exact altPattern_adj_ne false r₀.val (by simpa using h2)
    simp only [hnotAlt, ↓reduceIte]
    refine sum_zmod2_pair_eq_zero (p := r₀.castSucc) (q := r₀.succ)
      (by simp [Fin.ext_iff]) ?_ ?_
    · rw [hdel_iff, hdel_iff]
      have hseq : ∀ u : Fin j, (L (r₀.castSucc.succAbove u)).2 = (L (r₀.succ.succAbove u)).2 := by
        intro u
        rcases lt_trichotomy u.val r₀.val with hlt | heq | hgt
        · have h1 : u.castSucc < r₀.castSucc := Fin.lt_def.mpr hlt
          have h2 : u.castSucc < r₀.succ := Fin.lt_def.mpr (Nat.lt_succ_of_lt hlt)
          rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
        · have hu : u = r₀ := Fin.ext heq
          subst hu
          have h1 : ¬ (u.castSucc < u.castSucc) := lt_irrefl _
          have h2 : u.castSucc < u.succ := Fin.castSucc_lt_succ
          rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h1),
            Fin.succAbove_of_castSucc_lt _ _ h2]
          exact hr₀.symm
        · have h1 : r₀.castSucc ≤ u.castSucc := Fin.le_def.mpr (le_of_lt hgt)
          have h2 : r₀.succ ≤ u.castSucc := Fin.le_def.mpr hgt
          rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]
      exact ⟨fun h u => hseq u ▸ h u, fun h u => (hseq u).symm ▸ h u⟩
    · intro t htp htq hA
      rw [hdel_iff] at hA
      rcases lt_or_gt_of_ne htp with hlt | hgt
      · have hlt_val : t.val < r₀.val := Fin.lt_def.mp hlt
        let u₁ : Fin j := ⟨r₀.val - 1, by omega⟩
        let u₂ : Fin j := ⟨r₀.val, r₀.isLt⟩
        have hu1 : t.succAbove u₁ = r₀.castSucc := by
          have hle : t ≤ u₁.castSucc := Fin.le_def.mpr (by change t.val ≤ r₀.val - 1; omega)
          rw [Fin.succAbove_of_le_castSucc _ _ hle]
          ext; change (r₀.val - 1) + 1 = r₀.val; omega
        have hu2 : t.succAbove u₂ = r₀.succ := by
          have hle : t ≤ u₂.castSucc := Fin.le_def.mpr (by change t.val ≤ r₀.val; omega)
          exact Fin.succAbove_of_le_castSucc _ _ hle
        have e1 := hA u₁
        have e2 := hA u₂
        rw [hu1, hr₀] at e1
        rw [hu2] at e2
        rw [e1] at e2
        have hstep : u₂.val = u₁.val + 1 := by change r₀.val = (r₀.val - 1) + 1; omega
        rw [hstep] at e2
        exact altPattern_adj_ne true u₁.val e2
      · have hgt_val : r₀.val < t.val := Fin.lt_def.mp hgt
        have hgt' : r₀.val + 1 < t.val := by
          have hne : t.val ≠ r₀.val + 1 := fun h => htq (Fin.ext h)
          omega
        let u₁ : Fin j := ⟨r₀.val, r₀.isLt⟩
        let u₂ : Fin j := ⟨r₀.val + 1, by have := t.isLt; omega⟩
        have hu1 : t.succAbove u₁ = r₀.castSucc := by
          have hlt1 : u₁.castSucc < t := Fin.lt_def.mpr hgt_val
          exact Fin.succAbove_of_castSucc_lt _ _ hlt1
        have hu2 : t.succAbove u₂ = r₀.succ := by
          have hlt2 : u₂.castSucc < t := Fin.lt_def.mpr hgt'
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt2]
          rfl
        have e1 := hA u₁
        have e2 := hA u₂
        rw [hu1, hr₀] at e1
        rw [hu2] at e2
        rw [e1] at e2
        exact altPattern_adj_ne true r₀.val e2
  · have hadj' : ∀ r₀ : Fin j, (L r₀.castSucc).2 ≠ (L r₀.succ).2 := fun r₀ h => hadj ⟨r₀, h⟩
    have hpat : ∀ r : Fin (j + 1), (L r).2 = altPattern (L 0).2 r.val := by
      intro ⟨n, hn⟩
      induction n with
      | zero => rfl
      | succ n ih =>
        have hne : (L ⟨n, Nat.lt_of_succ_lt hn⟩).2 ≠ (L ⟨n + 1, hn⟩).2 :=
          hadj' ⟨n, Nat.lt_succ_iff.mp hn⟩
        have hprev := ih (Nat.lt_of_succ_lt hn)
        have hstep : altPattern (L 0).2 (n + 1) = !(altPattern (L 0).2 n) := by
          rw [altPattern_succ, ← not_altPattern]
        rw [hstep, ← hprev]
        cases h1 : (L ⟨n, Nat.lt_of_succ_lt hn⟩).2 <;> cases h2 : (L ⟨n + 1, hn⟩).2
        · exfalso; exact hne (by simp [h1, h2])
        · rfl
        · rfl
        · exfalso; exact hne (by simp [h1, h2])
    have hIsAlt : IsAlt L := by
      cases hb : (L 0).2
      · right
        rw [isAltSign_of_strictMono hmono]
        intro r; simpa [hb] using hpat r
      · left
        rw [isAltSign_of_strictMono hmono]
        intro r; simpa [hb] using hpat r
    simp only [hIsAlt, ↓reduceIte]
    have hinterior : ∀ t : Fin (j + 1), t ≠ 0 → t ≠ Fin.last j →
        ¬ IsAltSign true (L ∘ t.succAbove) := by
      intro t ht0 htl hA
      rw [hdel_iff] at hA
      have ht_pos : 1 ≤ t.val := Nat.one_le_iff_ne_zero.mpr (fun h => ht0 (Fin.ext h))
      have ht_lt : t.val < j := lt_of_le_of_ne (Nat.le_of_lt_succ t.isLt)
        (fun h => htl (Fin.ext h))
      let u₁ : Fin j := ⟨t.val - 1, by omega⟩
      let u₂ : Fin j := ⟨t.val, ht_lt⟩
      have hu1 : t.succAbove u₁ = ⟨t.val - 1, by omega⟩ := by
        have hlt1 : u₁.castSucc < t := Fin.lt_def.mpr (by change t.val - 1 < t.val; omega)
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt1]; rfl
      have hu2 : t.succAbove u₂ = ⟨t.val + 1, Nat.succ_lt_succ ht_lt⟩ := by
        have hle2 : t ≤ u₂.castSucc := Fin.le_def.mpr (le_refl _)
        rw [Fin.succAbove_of_le_castSucc _ _ hle2]; rfl
      have e1 := hA u₁
      have e2 := hA u₂
      rw [hu1, hpat] at e1
      rw [hu2, hpat] at e2
      have hsame : altPattern (L 0).2 (t.val + 1) = altPattern (L 0).2 (t.val - 1) := by
        have : t.val + 1 = (t.val - 1) + 2 := by omega
        rw [this, altPattern_succ, altPattern_succ, Bool.not_not]
      rw [hsame, e1] at e2
      have hstep : u₂.val = u₁.val + 1 := by change t.val = (t.val - 1) + 1; omega
      rw [hstep] at e2
      exact altPattern_adj_ne true u₁.val e2
    have h0_iff : IsAltSign true (L ∘ (0 : Fin (j + 1)).succAbove) ↔ (L 0).2 = false := by
      rw [hdel_iff]
      constructor
      · intro h
        have h0 := h ⟨0, hj⟩
        rw [Fin.succAbove_zero, hpat] at h0
        change altPattern (L 0).2 1 = altPattern true 0 at h0
        cases hb : (L 0).2
        · rfl
        · rw [hb] at h0; cases h0
      · intro hb u
        rw [Fin.succAbove_zero, hpat, Fin.val_succ, hb, altPattern_succ]
        rfl
    have hlast_iff : IsAltSign true (L ∘ (Fin.last j).succAbove) ↔ (L 0).2 = true := by
      rw [hdel_iff]
      constructor
      · intro h
        have h0 := h ⟨0, hj⟩
        rw [Fin.succAbove_last, hpat] at h0
        exact h0
      · intro hb u
        rw [Fin.succAbove_last, hpat, Fin.val_castSucc, hb]
    cases hb : (L 0).2
    · rw [Finset.sum_eq_single (0 : Fin (j + 1))]
      · have htrue : IsAltSign true (L ∘ (0 : Fin (j + 1)).succAbove) := h0_iff.mpr hb
        simp only [htrue, ↓reduceIte]
      · intro t _ ht0
        by_cases htl : t = Fin.last j
        · subst htl
          have hfalse : ¬ IsAltSign true (L ∘ (Fin.last j).succAbove) := by
            rw [hlast_iff, hb]; decide
          simp only [hfalse, ↓reduceIte]
        · simp only [hinterior t ht0 htl, ↓reduceIte]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [Finset.sum_eq_single (Fin.last j)]
      · have htrue : IsAltSign true (L ∘ (Fin.last j).succAbove) := hlast_iff.mpr hb
        simp only [htrue, ↓reduceIte]
      · intro t _ htl
        by_cases ht0 : t = 0
        · subst ht0
          have hfalse : ¬ IsAltSign true (L ∘ (0 : Fin (j + 1)).succAbove) := by
            rw [h0_iff, hb]; decide
          simp only [hfalse, ↓reduceIte]
        · simp only [hinterior t ht0 htl, ↓reduceIte]
      · intro h; exact False.elim (h (Finset.mem_univ _))

/-- **Simplex Facet Parity Lemma** (Appendix I, p. 69, lines 3349–3355):
In a `j`-simplex (`j ≥ 1`) whose vertex labels contain no opposite pair `(+i)` and `(-i)`, the
number of facets whose sorted labels alternate starting positively is odd (`1 : ZMod 2`) if and
only if the simplex itself is alternating. -/
theorem simplex_facet_parity {d j : ℕ} (hj : 1 ≤ j) (L : Fin (j + 1) → SignedLabel d)
    (hnopp : NoOpposite L) :
    ∑ t : Fin (j + 1), (if IsAltSign true (L ∘ t.succAbove) then (1 : ZMod 2) else 0) =
      if IsAlt L then 1 else 0 := by
  by_cases hinj : Function.Injective (fun r : Fin (j + 1) => (L r).1)
  · let π : Equiv.Perm (Fin (j + 1)) := Tuple.sort (fun r : Fin (j + 1) => (L r).1)
    have hmono : StrictMono (fun r : Fin (j + 1) => (L (π r)).1) :=
      (Tuple.monotone_sort _).strictMono_of_injective (hinj.comp π.injective)
    have hsum : ∑ t : Fin (j + 1),
        (if IsAltSign true (L ∘ t.succAbove) then (1 : ZMod 2) else 0) =
      ∑ t' : Fin (j + 1),
        (if IsAltSign true ((L ∘ π) ∘ t'.succAbove) then (1 : ZMod 2) else 0) := by
      rw [← Equiv.sum_comp π]
      refine Finset.sum_congr rfl fun t' _ => ?_
      have hcomp : (L ∘ (π t').succAbove) ∘ succAboveConj π t' = (L ∘ π) ∘ t'.succAbove := by
        funext u
        simp [Function.comp_apply, succAboveConj_spec]
      have hiff : IsAltSign true ((L ∘ π) ∘ t'.succAbove) ↔
          IsAltSign true (L ∘ (π t').succAbove) := by
        rw [← hcomp, isAltSign_comp_perm]
      simp [hiff]
    rw [hsum, parity_sorted_case hj (L ∘ π) hmono]
    simp [isAlt_comp_perm]
  · simp only [Function.Injective] at hinj
    push Not at hinj
    obtain ⟨p, q, heq_idx, hpq⟩ := hinj
    have hLpq : L p = L q := Prod.ext heq_idx (hnopp p q heq_idx)
    have hnotAlt : ¬ IsAlt L := by
      have hnotSign : ∀ b : Bool, ¬ IsAltSign b L := by
        rintro b ⟨π, hmono, _⟩
        have hp' : π (π.symm p) = p := Equiv.apply_symm_apply π p
        have hq' : π (π.symm q) = q := Equiv.apply_symm_apply π q
        have hinj' := hmono.injective
        have : π.symm p = π.symm q := hinj' (by simp [hp', hq', heq_idx])
        exact hpq (by simpa using congrArg π this)
      rintro (ht | hf)
      · exact hnotSign true ht
      · exact hnotSign false hf
    simp only [hnotAlt, ↓reduceIte]
    refine sum_zmod2_pair_eq_zero hpq ?_ ?_
    · let π := Equiv.swap p q
      have hLπ : L ∘ π = L := by
        funext r
        simp only [Function.comp_apply, π]
        by_cases hrp : r = p
        · subst hrp; simp [hLpq]
        · by_cases hrq : r = q
          · subst hrq; simp [hLpq]
          · simp [Equiv.swap_apply_of_ne_of_ne hrp hrq]
      have hcomp : (L ∘ q.succAbove) ∘ succAboveConj π p = L ∘ p.succAbove := by
        funext u
        have h1 := succAboveConj_spec π p u
        simp only [π, Equiv.swap_apply_left] at h1
        calc L (q.succAbove (succAboveConj π p u))
            = L (π (p.succAbove u)) := by rw [h1]
          _ = (L ∘ π) (p.succAbove u) := rfl
          _ = L (p.succAbove u) := by rw [hLπ]
      rw [← hcomp, isAltSign_comp_perm]
    · intro t htp htq ⟨π', hmono', _⟩
      obtain ⟨up, hup⟩ := (succAboveSubtypeEquiv t).surjective ⟨p, htp.symm⟩
      obtain ⟨uq, huq⟩ := (succAboveSubtypeEquiv t).surjective ⟨q, htq.symm⟩
      have hup' : t.succAbove up = p := Subtype.ext_iff.mp hup
      have huq' : t.succAbove uq = q := Subtype.ext_iff.mp huq
      have hinj_del : Function.Injective (fun u : Fin j => (L (t.succAbove u)).1) := by
        intro u₁ u₂ hu
        have h_eq : (L (t.succAbove (π' (π'.symm u₁)))).1 =
            (L (t.succAbove (π' (π'.symm u₂)))).1 := by
          simpa using hu
        exact π'.symm.injective (hmono'.injective h_eq)
      have : up = uq := hinj_del (by simp [hup', huq', heq_idx])
      exact hpq (by rw [← hup', ← huq', this])

/-! ### Part 2: Barycentric Subdivision and the `ℓ¹`-Sphere Borsuk–Ulam Theorem -/

/-- The `ℓ¹` unit sphere (octahedron) `Σ^d = { x : Fin (d + 1) → ℝ | ∑ k, |x k| = 1 }`. -/
def l1Sphere (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  { x | ∑ k : Fin (d + 1), |x k| = 1 }

private lemma neg_mem_l1Sphere {d : ℕ} {x : Fin (d + 1) → ℝ} (hx : x ∈ l1Sphere d) :
    -x ∈ l1Sphere d := by
  simpa [l1Sphere, abs_neg] using hx

private lemma l1Sphere_nonempty (d : ℕ) : (l1Sphere d).Nonempty := by
  refine ⟨fun k => if k = 0 then (1 : ℝ) else 0, ?_⟩
  show ∑ k : Fin (d + 1), |if k = 0 then (1 : ℝ) else 0| = 1
  rw [Finset.sum_eq_single (0 : Fin (d + 1))]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma isCompact_l1Sphere (d : ℕ) : IsCompact (l1Sphere d) := by
  have hcont_sum : Continuous (fun x : Fin (d + 1) → ℝ => ∑ k : Fin (d + 1), |x k|) := by
    suffices ∀ s : Finset (Fin (d + 1)),
        Continuous (fun x : Fin (d + 1) → ℝ => ∑ k ∈ s, |x k|) from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_apply a).abs.add ih
  have hclosed : IsClosed (l1Sphere d) := isClosed_eq hcont_sum continuous_const
  have hsub : l1Sphere d ⊆ Metric.closedBall (0 : Fin (d + 1) → ℝ) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
    rw [Real.norm_eq_abs, ← hx]
    exact Finset.single_le_sum (fun i _ => abs_nonneg (x i)) (Finset.mem_univ k)
  exact IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) hclosed hsub

/-- Single barycentric subdivision step: for an `(n - 1)`-simplex `σ : Fin n → E` and a
permutation `π : Perm (Fin n)`, vertex `r` is the average of `{ σ (π s) | r ≤ s }`. -/
private noncomputable def bary {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (σ : Fin n → E) (π : Equiv.Perm (Fin n)) : Fin n → E :=
  fun r => (((Finset.Ici r).card : ℝ)⁻¹) • ∑ s ∈ Finset.Ici r, σ (π s)

/-- `K`-fold iterated barycentric subdivision of `σ`, indexed by `Fin K → Perm (Fin n)`. -/
private noncomputable def baryK {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} :
    (K : ℕ) → (Fin n → E) → (Fin K → Equiv.Perm (Fin n)) → (Fin n → E)
  | 0, σ, _ => σ
  | K + 1, σ, πs => baryK K (bary σ (πs 0)) (πs ∘ Fin.succ)

private lemma bary_neg {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (σ : Fin n → E) (π : Equiv.Perm (Fin n)) :
    bary (-σ) π = -bary σ π := by
  funext r
  simp [bary, Finset.sum_neg_distrib, smul_neg]

private lemma baryK_neg {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (K : ℕ) (σ : Fin n → E) (πs : Fin K → Equiv.Perm (Fin n)) :
    baryK K (-σ) πs = -baryK K σ πs := by
  induction K generalizing σ with
  | zero => rfl
  | succ K ih =>
    simp only [baryK, bary_neg]
    exact ih (bary σ (πs 0)) (πs ∘ Fin.succ)

private lemma ici_succ_eq_map {j : ℕ} (u : Fin j) :
    Finset.Ici u.succ = (Finset.Ici u).map ⟨Fin.succ, Fin.succ_injective j⟩ := by
  ext s
  simp only [Finset.mem_Ici, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · refine Fin.cases ?_ (fun v => ?_) s
    · intro h0
      have hval : u.val + 1 ≤ 0 := Fin.le_def.mp h0
      omega
    · intro hv
      exact ⟨v, Fin.succ_le_succ_iff.mp hv, rfl⟩
  · rintro ⟨v, huv, rfl⟩
    exact Fin.succ_le_succ_iff.mpr huv

/-- Decomposition `(k, e) ↦ Fin.cases k (k.succAbove ∘ e)` identifying
`Fin (j + 1) × Perm (Fin j) ≃ Perm (Fin (j + 1))`. -/
private noncomputable def permDecomposeZero (j : ℕ) :
    Fin (j + 1) × Equiv.Perm (Fin j) ≃ Equiv.Perm (Fin (j + 1)) := by
  let mkFun : Fin (j + 1) × Equiv.Perm (Fin j) → (Fin (j + 1) → Fin (j + 1)) :=
    fun p => Fin.cases p.1 (fun x => p.1.succAbove (p.2 x))
  have hmk_bij : ∀ p, Function.Bijective (mkFun p) := by
    intro p
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro a b
    refine Fin.cases ?_ (fun x => ?_) a <;> refine Fin.cases ?_ (fun y => ?_) b
    · intro _; rfl
    · intro h
      exact False.elim (Fin.succAbove_ne p.1 (p.2 y) h.symm)
    · intro h
      exact False.elim (Fin.succAbove_ne p.1 (p.2 x) h)
    · intro h
      exact congrArg Fin.succ (p.2.injective (Fin.succAbove_right_injective h))
  let toPerm : Fin (j + 1) × Equiv.Perm (Fin j) → Equiv.Perm (Fin (j + 1)) :=
    fun p => Equiv.ofBijective (mkFun p) (hmk_bij p)
  refine Equiv.ofBijective toPerm ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩)
  · intro ⟨k₁, e₁⟩ ⟨k₂, e₂⟩ h
    have h0 : toPerm (k₁, e₁) 0 = toPerm (k₂, e₂) 0 := by rw [h]
    have hk : k₁ = k₂ := by simpa [toPerm, mkFun] using h0
    subst hk
    refine Prod.ext rfl (Equiv.ext fun x => ?_)
    have hx : toPerm (k₁, e₁) x.succ = toPerm (k₁, e₂) x.succ := by rw [h]
    have hx' : k₁.succAbove (e₁ x) = k₁.succAbove (e₂ x) := by simpa [toPerm, mkFun] using hx
    exact Fin.succAbove_right_injective hx'
  · simp [Fintype.card_perm, Nat.factorial_succ]

private lemma permDecomposeZero_apply_succ {j : ℕ} (k : Fin (j + 1)) (e : Equiv.Perm (Fin j))
    (x : Fin j) :
    permDecomposeZero j (k, e) x.succ = k.succAbove (e x) := by
  simp [permDecomposeZero]

private lemma bary_del_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {j : ℕ}
    (σ : Fin (j + 1) → E) (k : Fin (j + 1)) (e : Equiv.Perm (Fin j)) :
    bary σ (permDecomposeZero j (k, e)) ∘ (0 : Fin (j + 1)).succAbove =
      bary (σ ∘ k.succAbove) e := by
  funext u
  rw [Function.comp_apply, Fin.succAbove_zero]
  simp only [bary, ici_succ_eq_map u, Finset.card_map, Finset.sum_map,
    Function.Embedding.coeFn_mk, permDecomposeZero_apply_succ]
  rfl

private lemma bary_del_succ_swap {E : Type*} [AddCommGroup E] [Module ℝ E] {j : ℕ}
    (σ : Fin (j + 1) → E) (π : Equiv.Perm (Fin (j + 1))) (u : Fin j) :
    bary σ (π * Equiv.swap u.castSucc u.succ) ∘ (u.succ).succAbove =
      bary σ π ∘ (u.succ).succAbove := by
  funext w
  simp only [Function.comp_apply, bary]
  congr 1
  let r := (u.succ).succAbove w
  have hr_ne : r ≠ u.succ := Fin.succAbove_ne u.succ w
  let sw := Equiv.swap u.castSucc u.succ
  refine Finset.sum_bij (fun q _ => sw q) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_Ici] at hq ⊢
    by_cases h1 : q = u.castSucc
    · subst h1
      simp only [sw, Equiv.swap_apply_left]
      exact le_trans hq (le_of_lt Fin.castSucc_lt_succ)
    · by_cases h2 : q = u.succ
      · subst h2
        simp only [sw, Equiv.swap_apply_right]
        have hr_lt : r < u.succ := lt_of_le_of_ne hq hr_ne
        exact Fin.le_def.mpr (Nat.lt_succ_iff.mp (Fin.lt_def.mp hr_lt))
      · simp only [sw, Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact hq
  · intro q₁ _ q₂ _ h
    exact sw.injective h
  · intro q hq
    refine ⟨sw q, ?_, Equiv.swap_apply_self _ _ _⟩
    simp only [Finset.mem_Ici] at hq ⊢
    by_cases h1 : q = u.castSucc
    · subst h1
      simp only [sw, Equiv.swap_apply_left]
      exact le_trans hq (le_of_lt Fin.castSucc_lt_succ)
    · by_cases h2 : q = u.succ
      · subst h2
        simp only [sw, Equiv.swap_apply_right]
        have hr_lt : r < u.succ := lt_of_le_of_ne hq hr_ne
        exact Fin.le_def.mpr (Nat.lt_succ_iff.mp (Fin.lt_def.mp hr_lt))
      · simp only [sw, Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact hq
  · intro q _
    rfl

/-- Equivalence `α × (Fin K → α) ≃ (Fin (K + 1) → α)` splitting off slot `0`. -/
private def consEquiv (α : Type*) (K : ℕ) :
    α × (Fin K → α) ≃ (Fin (K + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, f ∘ Fin.succ)
  left_inv p := by ext <;> simp
  right_inv f := by
    funext i
    exact Fin.cases (by simp) (fun _ => by simp) i

/-- Equivalence `(Fin m → α) × α ≃ (Fin (m + 1) → α)` splitting off `Fin.last m`. -/
private def snocEquiv (α : Type*) (m : ℕ) :
    (Fin m → α) × α ≃ (Fin (m + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (f ∘ Fin.castSucc, f (Fin.last m))
  left_inv p := Prod.ext (funext fun _ => by simp) (by simp)
  right_inv f := by
    funext i
    exact Fin.lastCases (by simp) (fun _ => by simp) i

/-- Mod-2 boundary sum identity for `K`-fold barycentric subdivision: for any `(j - 1)`-simplex
indicator `P : (Fin j → E) → ZMod 2`, summing the facet sum of `P` over all simplices in the `K`-th
barycentric subdivision of `σ` leaves only the `K`-th barycentric subdivisions of the `j + 1`
initial facets of `σ`. -/
private lemma baryK_boundary_sum {E : Type*} [AddCommGroup E] [Module ℝ E] {j : ℕ}
    (P : (Fin j → E) → ZMod 2) (K : ℕ) (σ : Fin (j + 1) → E) :
    ∑ πs : Fin K → Equiv.Perm (Fin (j + 1)),
        ∑ t : Fin (j + 1), P (baryK K σ πs ∘ t.succAbove) =
      ∑ k : Fin (j + 1), ∑ ρs : Fin K → Equiv.Perm (Fin j),
        P (baryK K (σ ∘ k.succAbove) ρs) := by
  induction K generalizing σ with
  | zero =>
    rw [Fintype.sum_unique]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_unique]
    rfl
  | succ K ih =>
    rw [← Equiv.sum_comp (consEquiv (Equiv.Perm (Fin (j + 1))) K), Fintype.sum_prod_type]
    have hstep : ∀ π₀ : Equiv.Perm (Fin (j + 1)),
        ∑ πs' : Fin K → Equiv.Perm (Fin (j + 1)),
          ∑ t : Fin (j + 1),
            P (baryK (K + 1) σ (consEquiv _ K (π₀, πs')) ∘ t.succAbove) =
        ∑ t : Fin (j + 1), ∑ ρs' : Fin K → Equiv.Perm (Fin j),
          P (baryK K (bary σ π₀ ∘ t.succAbove) ρs') := by
      intro π₀
      have heq : ∀ πs' : Fin K → Equiv.Perm (Fin (j + 1)),
          baryK (K + 1) σ (consEquiv _ K (π₀, πs')) = baryK K (bary σ π₀) πs' := by
        intro πs'
        simp [consEquiv, baryK]
      simp_rw [heq]
      exact ih (bary σ π₀)
    simp_rw [hstep]
    rw [Finset.sum_comm]
    rw [Fin.sum_univ_succ (f := fun t : Fin (j + 1) =>
      ∑ x : Equiv.Perm (Fin (j + 1)), ∑ ρs' : Fin K → Equiv.Perm (Fin j),
        P (baryK K (bary σ x ∘ t.succAbove) ρs'))]
    have hsucc_zero : ∀ u : Fin j,
        ∑ x : Equiv.Perm (Fin (j + 1)), ∑ ρs' : Fin K → Equiv.Perm (Fin j),
          P (baryK K (bary σ x ∘ (u.succ).succAbove) ρs') = 0 := by
      intro u
      let sw := Equiv.swap u.castSucc u.succ
      refine sum_zmod2_eq_zero_of_involution _ (fun x => x * sw) ?_ ?_ ?_
      · intro x
        ext v
        simp [sw]
      · intro x h
        have h1 := congrFun (congrArg DFunLike.coe (congrArg (fun p => x.symm * p) h)) u.castSucc
        simp only [Equiv.Perm.mul_apply, Equiv.symm_apply_apply, sw, Equiv.swap_apply_left] at h1
        exact ne_of_gt Fin.castSucc_lt_succ h1
      · intro x
        refine Finset.sum_congr rfl fun ρs' _ => ?_
        rw [bary_del_succ_swap]
    simp only [hsucc_zero, Finset.sum_const_zero, add_zero]
    rw [← Equiv.sum_comp (permDecomposeZero j), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Equiv.sum_comp (consEquiv (Equiv.Perm (Fin j)) K), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Finset.sum_congr rfl fun ρs' _ => ?_
    rw [bary_del_zero]
    rfl

private lemma finset_sum_const_real_smul {α E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset α) (v : E) :
    ∑ _x ∈ s, v = (s.card : ℝ) • v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ih]
    push_cast
    rw [add_smul, one_smul, add_comm]

/-- One barycentric subdivision step contracts the vertex diameter of any `j`-simplex (`j ≤ d`)
by a factor of at most `d / (d + 1)`. -/
private lemma bary_diam_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {d j : ℕ} (hjd : j ≤ d) {σ : Fin (j + 1) → E} {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ p q : Fin (j + 1), ‖σ p - σ q‖ ≤ D)
    (π : Equiv.Perm (Fin (j + 1))) (r₁ r₂ : Fin (j + 1)) :
    ‖bary σ π r₁ - bary σ π r₂‖ ≤ ((d : ℝ) / ((d : ℝ) + 1)) * D := by
  suffices h_le : ∀ u₁ u₂ : Fin (j + 1), u₁ ≤ u₂ →
      ‖bary σ π u₁ - bary σ π u₂‖ ≤ ((d : ℝ) / ((d : ℝ) + 1)) * D by
    rcases le_total r₁ r₂ with h12 | h21
    · exact h_le r₁ r₂ h12
    · rw [norm_sub_rev]
      exact h_le r₂ r₁ h21
  intro u₁ u₂ hu
  let I := Finset.Ici u₁
  let I₁ := Finset.Ici u₂
  have hsub : I₁ ⊆ I := fun x hx => Finset.mem_Ici.mpr (le_trans hu (Finset.mem_Ici.mp hx))
  let I₂ := I \ I₁
  have hdisj : Disjoint I₁ I₂ := Finset.disjoint_sdiff
  have hunion : I₁ ∪ I₂ = I := Finset.union_sdiff_of_subset hsub
  have ha_pos_nat : 1 ≤ I₁.card :=
    Finset.Nonempty.card_pos ⟨u₂, Finset.mem_Ici.mpr (le_refl u₂)⟩
  have hb_le_nat : I.card ≤ j + 1 := by
    simpa using Finset.card_le_univ I
  have hcard_add : I.card = I₁.card + I₂.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  let a : ℝ := I₁.card
  let b : ℝ := I.card
  have ha_ge_one : (1 : ℝ) ≤ a := by
    dsimp only [a]; exact Nat.one_le_cast.mpr ha_pos_nat
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha_ge_one
  have hb_le_d : b ≤ (d : ℝ) + 1 := by
    have h1 : I.card ≤ d + 1 := le_trans hb_le_nat (Nat.add_le_add_right hjd 1)
    have h2 : (I.card : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := Nat.cast_le.mpr h1
    simpa [b] using h2
  have hab : a ≤ b := Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hI₂_card : (I₂.card : ℝ) = b - a := by
    have h1 : (I.card : ℝ) = (I₁.card : ℝ) + (I₂.card : ℝ) := by exact_mod_cast hcard_add
    dsimp only [a, b]; linarith
  have hdiff_eq : bary σ π u₁ - bary σ π u₂ =
      ((a * b)⁻¹) • ∑ q ∈ I₂, ∑ q' ∈ I₁, (σ (π q) - σ (π q')) := by
    have hsum_split : ∑ s ∈ I, σ (π s) = (∑ q' ∈ I₁, σ (π q')) + ∑ q ∈ I₂, σ (π q) := by
      rw [← hunion, Finset.sum_union hdisj]
    have hdouble : ∑ q ∈ I₂, ∑ q' ∈ I₁, (σ (π q) - σ (π q')) =
        a • (∑ q ∈ I₂, σ (π q)) - (b - a) • ∑ q' ∈ I₁, σ (π q') := by
      simp_rw [Finset.sum_sub_distrib, finset_sum_const_real_smul]
      rw [← Finset.smul_sum, hI₂_card]
    rw [hdouble, smul_sub, smul_smul, smul_smul]
    have hc1 : (a * b)⁻¹ * a = b⁻¹ := by
      field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]
    have hc2 : (a * b)⁻¹ * (b - a) = a⁻¹ - b⁻¹ := by
      field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]
    rw [hc1, hc2]
    change b⁻¹ • ∑ s ∈ I, σ (π s) - a⁻¹ • ∑ q' ∈ I₁, σ (π q') = _
    rw [hsum_split, smul_add, sub_smul]
    abel
  rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt (mul_pos ha_pos hb_pos)))]
  have hsum_norm : ‖∑ q ∈ I₂, ∑ q' ∈ I₁, (σ (π q) - σ (π q'))‖ ≤ (b - a) * (a * D) := by
    calc ‖∑ q ∈ I₂, ∑ q' ∈ I₁, (σ (π q) - σ (π q'))‖
        ≤ ∑ q ∈ I₂, ‖∑ q' ∈ I₁, (σ (π q) - σ (π q'))‖ := norm_sum_le _ _
      _ ≤ ∑ _q ∈ I₂, ∑ _q' ∈ I₁, D := by
          refine Finset.sum_le_sum fun q _ => ?_
          exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun q' _ => hdiam _ _)
      _ = (I₂.card : ℝ) * ((I₁.card : ℝ) * D) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (b - a) * (a * D) := by rw [hI₂_card]
  calc (a * b)⁻¹ * ‖∑ q ∈ I₂, ∑ q' ∈ I₁, (σ (π q) - σ (π q'))‖
      ≤ (a * b)⁻¹ * ((b - a) * (a * D)) :=
        mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr (le_of_lt (mul_pos ha_pos hb_pos)))
    _ = ((b - a) / b) * D := by
        field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]
    _ ≤ ((d : ℝ) / ((d : ℝ) + 1)) * D := by
        refine mul_le_mul_of_nonneg_right ?_ hD
        have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
        rw [div_le_div_iff₀ hb_pos hd1]
        nlinarith

private lemma baryK_diam_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {d j : ℕ} (hjd : j ≤ d) (K : ℕ) {σ : Fin (j + 1) → E} {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ p q : Fin (j + 1), ‖σ p - σ q‖ ≤ D)
    (πs : Fin K → Equiv.Perm (Fin (j + 1))) (r₁ r₂ : Fin (j + 1)) :
    ‖baryK K σ πs r₁ - baryK K σ πs r₂‖ ≤ ((d : ℝ) / ((d : ℝ) + 1)) ^ K * D := by
  induction K generalizing σ D with
  | zero =>
    simpa [baryK] using hdiam r₁ r₂
  | succ K ih =>
    have hc_nonneg : 0 ≤ (d : ℝ) / ((d : ℝ) + 1) := by positivity
    have hstep := ih (D := ((d : ℝ) / ((d : ℝ) + 1)) * D) (mul_nonneg hc_nonneg hD)
      (fun p q => bary_diam_le hjd hD hdiam (πs 0) p q) (πs ∘ Fin.succ)
    simpa [baryK, pow_succ, mul_assoc] using hstep

/-- Standard coordinate basis vector `e_u` in `Fin (d + 1) → ℝ`. -/
private def stdBasis (d : ℕ) (u : Fin (d + 1)) : Fin (d + 1) → ℝ :=
  fun i => if i = u then 1 else 0

/-- Initial orthant `m`-simplex of the upper hemisphere `H_m ⊆ Σ^d` (`m ≤ d`) for sign choice
`ε : Fin m → Bool`, with vertices `(±e_0, ..., ±e_{m-1}, +e_m)`. -/
private def orthantSimplex (d m : ℕ) (hm : m ≤ d) (ε : Fin m → Bool) :
    Fin (m + 1) → (Fin (d + 1) → ℝ) :=
  Fin.lastCases
    (stdBasis d ⟨m, Nat.lt_succ_of_le hm⟩)
    (fun u => (if ε u then (1 : ℝ) else -1) •
      stdBasis d ⟨u.val, Nat.lt_succ_of_le (le_trans (le_of_lt u.isLt) hm)⟩)

private def orthantFlatFacet (d : ℕ) (s : Fin (d + 1) → ℝ) : Set (Fin (d + 1) → ℝ) :=
  { x | (∀ i : Fin (d + 1), 0 ≤ s i * x i) ∧ ∑ i : Fin (d + 1), s i * x i = 1 }

private lemma orthantFlatFacet_subset_l1Sphere {d : ℕ} {s : Fin (d + 1) → ℝ}
    (hs : ∀ i, |s i| = 1) :
    orthantFlatFacet d s ⊆ l1Sphere d := by
  rintro x ⟨hnonneg, hsum⟩
  show ∑ i : Fin (d + 1), |x i| = 1
  have hterm : ∀ i : Fin (d + 1), |x i| = s i * x i := by
    intro i
    calc |x i| = 1 * |x i| := (one_mul _).symm
      _ = |s i| * |x i| := by rw [hs i]
      _ = |s i * x i| := (abs_mul _ _).symm
      _ = s i * x i := abs_of_nonneg (hnonneg i)
  simp_rw [hterm]
  exact hsum

private lemma bary_mem_orthantFlatFacet {d n : ℕ} {s : Fin (d + 1) → ℝ}
    {σ : Fin n → (Fin (d + 1) → ℝ)} (hσ : ∀ q, σ q ∈ orthantFlatFacet d s)
    (π : Equiv.Perm (Fin n)) (r : Fin n) :
    bary σ π r ∈ orthantFlatFacet d s := by
  have hcard_pos : 0 < ((Finset.Ici r).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨r, Finset.mem_Ici.mpr (le_refl r)⟩)
  have hmul : ∀ i : Fin (d + 1),
      s i * bary σ π r i =
        (((Finset.Ici r).card : ℝ)⁻¹) * ∑ q ∈ Finset.Ici r, s i * σ (π q) i := by
    intro i
    simp only [bary, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [← mul_assoc, mul_comm (s i), mul_assoc, Finset.mul_sum]
  constructor
  · intro i
    rw [hmul i]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hcard_pos))
      (Finset.sum_nonneg fun q _ => (hσ (π q)).1 i)
  · show ∑ i : Fin (d + 1), s i * bary σ π r i = 1
    simp_rw [hmul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [(hσ _).2, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (ne_of_gt hcard_pos)

private lemma baryK_orthantSimplex_mem_l1Sphere {d m : ℕ} (hm : m ≤ d)
    (ε : Fin m → Bool) (K : ℕ) (πs : Fin K → Equiv.Perm (Fin (m + 1))) (r : Fin (m + 1)) :
    baryK K (orthantSimplex d m hm ε) πs r ∈ l1Sphere d := by
  let s : Fin (d + 1) → ℝ := fun i =>
    if h : i.val < m then (if ε ⟨i.val, h⟩ then 1 else -1) else 1
  have hs_abs : ∀ i, |s i| = 1 := by
    intro i; dsimp [s]; split_ifs <;> norm_num
  have hinit : ∀ q : Fin (m + 1), orthantSimplex d m hm ε q ∈ orthantFlatFacet d s := by
    intro q
    refine Fin.lastCases ?_ (fun u => ?_) q
    · simp only [orthantSimplex, Fin.lastCases_last]
      constructor
      · intro i
        by_cases hi : i = ⟨m, Nat.lt_succ_of_le hm⟩
        · subst hi; simp [s, stdBasis]
        · simp [stdBasis, hi]
      · rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_of_le hm⟩]
        · simp [s, stdBasis]
        · intro i _ hi; simp [stdBasis, hi]
        · intro h; exact False.elim (h (Finset.mem_univ _))
    · simp only [orthantSimplex, Fin.lastCases_castSucc]
      have hsiu : s ⟨u.val, Nat.lt_succ_of_le (le_trans (le_of_lt u.isLt) hm)⟩ =
          if ε u then 1 else -1 := by
        simp [s, u.isLt]
      constructor
      · intro i
        by_cases hi : i = ⟨u.val, Nat.lt_succ_of_le (le_trans (le_of_lt u.isLt) hm)⟩
        · subst hi
          simp only [Pi.smul_apply, smul_eq_mul, stdBasis, ↓reduceIte, mul_one, hsiu]
          cases ε u <;> norm_num
        · simp [stdBasis, hi]
      · rw [Finset.sum_eq_single ⟨u.val, Nat.lt_succ_of_le (le_trans (le_of_lt u.isLt) hm)⟩]
        · simp only [Pi.smul_apply, smul_eq_mul, stdBasis, ↓reduceIte, mul_one, hsiu]
          cases ε u <;> norm_num
        · intro i _ hi; simp [stdBasis, hi]
        · intro h; exact False.elim (h (Finset.mem_univ _))
  have hK : ∀ (K' : ℕ) (σ : Fin (m + 1) → (Fin (d + 1) → ℝ)),
      (∀ q, σ q ∈ orthantFlatFacet d s) →
      ∀ (πs' : Fin K' → Equiv.Perm (Fin (m + 1))) (q : Fin (m + 1)),
        baryK K' σ πs' q ∈ orthantFlatFacet d s := by
    intro K'
    induction K' with
    | zero => intro σ hσ _ q; exact hσ q
    | succ K' ih =>
      intro σ hσ πs' q
      exact ih (bary σ (πs' 0)) (fun q' => bary_mem_orthantFlatFacet hσ (πs' 0) q')
        (πs' ∘ Fin.succ) q
  exact orthantFlatFacet_subset_l1Sphere hs_abs (hK K _ hinit πs r)

private lemma orthantSimplex_diam_le_two {d m : ℕ} (hm : m ≤ d) (ε : Fin m → Bool)
    (p q : Fin (m + 1)) :
    ‖orthantSimplex d m hm ε p - orthantSimplex d m hm ε q‖ ≤ 2 := by
  have hnorm_le_one : ∀ r : Fin (m + 1), ‖orthantSimplex d m hm ε r‖ ≤ 1 := by
    intro r
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    refine Fin.lastCases ?_ (fun u => ?_) r
    · simp only [orthantSimplex, Fin.lastCases_last, stdBasis]
      split_ifs <;> norm_num
    · simp only [orthantSimplex, Fin.lastCases_castSucc, Pi.smul_apply, smul_eq_mul, stdBasis]
      cases ε u <;> split_ifs <;> norm_num
  calc ‖orthantSimplex d m hm ε p - orthantSimplex d m hm ε q‖
      ≤ ‖orthantSimplex d m hm ε p‖ + ‖orthantSimplex d m hm ε q‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (hnorm_le_one p) (hnorm_le_one q)
    _ = 2 := by norm_num

private lemma orthantSimplex_del_castSucc_update {d m : ℕ} (hm1 : m + 1 ≤ d)
    (ε : Fin (m + 1) → Bool) (u : Fin (m + 1)) :
    orthantSimplex d (m + 1) hm1 (Function.update ε u (!ε u)) ∘ (u.castSucc).succAbove =
      orthantSimplex d (m + 1) hm1 ε ∘ (u.castSucc).succAbove := by
  funext w
  simp only [Function.comp_apply]
  have h_eq : ∀ r : Fin (m + 2), r ≠ u.castSucc →
      orthantSimplex d (m + 1) hm1 (Function.update ε u (!ε u)) r =
        orthantSimplex d (m + 1) hm1 ε r := by
    intro r
    refine Fin.lastCases ?_ (fun v => ?_) r
    · intro _
      simp [orthantSimplex]
    · intro hv
      have hvu : v ≠ u := fun h => hv (by rw [h])
      simp [orthantSimplex, Function.update_of_ne hvu]
  exact h_eq ((u.castSucc).succAbove w) (Fin.succAbove_ne u.castSucc w)

private lemma orthantSimplex_del_last_true {d m : ℕ} (hm1 : m + 1 ≤ d) (ε₀ : Fin m → Bool) :
    orthantSimplex d (m + 1) hm1 (Fin.snoc ε₀ true) ∘ (Fin.last (m + 1)).succAbove =
      orthantSimplex d m (le_trans (Nat.le_succ m) hm1) ε₀ := by
  funext r
  rw [Function.comp_apply, Fin.succAbove_last]
  refine Fin.lastCases ?_ (fun v => ?_) r
  · simp [orthantSimplex]
  · simp [orthantSimplex]

private lemma orthantSimplex_del_last_false {d m : ℕ} (hm1 : m + 1 ≤ d) (ε₀ : Fin m → Bool) :
    orthantSimplex d (m + 1) hm1 (Fin.snoc (fun v => !ε₀ v) false) ∘
        (Fin.last (m + 1)).succAbove =
      -orthantSimplex d m (le_trans (Nat.le_succ m) hm1) ε₀ := by
  funext r
  rw [Function.comp_apply, Fin.succAbove_last]
  refine Fin.lastCases ?_ (fun v => ?_) r
  · ext i
    simp [orthantSimplex]
  · ext i
    simp only [orthantSimplex, Fin.lastCases_castSucc, Fin.snoc_castSucc, Fin.val_castSucc,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    cases ε₀ v <;> simp

/-- **Borsuk–Ulam Theorem on the `ℓ¹` unit sphere `Σ^d`** (Appendix I, p. 69, lines 3338–3361):
Every continuous antipodal (`F(-x) = -F(x)`) map `F : Σ^d → ℝ^d` has a zero on `Σ^d`. -/
theorem borsuk_ulam_l1Sphere {d : ℕ} {F : (Fin (d + 1) → ℝ) → (Fin d → ℝ)}
    (hcont : ContinuousOn F (l1Sphere d))
    (hodd : ∀ x ∈ l1Sphere d, F (-x) = -F x) :
    ∃ x ∈ l1Sphere d, F x = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · obtain ⟨x, hx⟩ := l1Sphere_nonempty 0
    exact ⟨x, hx, funext fun i => Fin.elim0 i⟩
  · have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    by_contra hno_zero
    push Not at hno_zero
    have hnorm_cont : ContinuousOn (fun x => ‖F x‖) (l1Sphere d) := hcont.norm
    obtain ⟨x_min, hx_min_mem, hx_min⟩ :=
      (isCompact_l1Sphere d).exists_isMinOn (l1Sphere_nonempty d) hnorm_cont
    let δ : ℝ := ‖F x_min‖
    have hδ_pos : 0 < δ := norm_pos_iff.mpr (hno_zero x_min hx_min_mem)
    have hδ_le : ∀ x ∈ l1Sphere d, δ ≤ ‖F x‖ := fun x hx => hx_min hx
    -- Antipodally consistent argmax-sign labeling `lbl : (Fin (d + 1) → ℝ) → SignedLabel d`
    let maxIdxSet (x : Fin (d + 1) → ℝ) : Finset (Fin d) :=
      Finset.filter (fun i : Fin d => ∀ j : Fin d, |F x j| ≤ |F x i|) Finset.univ
    have hmaxIdx_ne : ∀ x : Fin (d + 1) → ℝ, (maxIdxSet x).Nonempty := by
      intro x
      obtain ⟨i, _, hi⟩ :=
        Finset.exists_max_image Finset.univ (fun j : Fin d => |F x j|) Finset.univ_nonempty
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j => hi j (Finset.mem_univ j)⟩⟩
    let idx (x : Fin (d + 1) → ℝ) : Fin d := (maxIdxSet x).min' (hmaxIdx_ne x)
    let lbl (x : Fin (d + 1) → ℝ) : SignedLabel d := (idx x, decide (0 < F x (idx x)))
    have hidx_max : ∀ (x : Fin (d + 1) → ℝ) (j : Fin d), |F x j| ≤ |F x (idx x)| := by
      intro x j
      exact (Finset.mem_filter.mp (Finset.min'_mem (maxIdxSet x) (hmaxIdx_ne x))).2 j
    have hidx_norm : ∀ x ∈ l1Sphere d, δ ≤ |F x (idx x)| := by
      intro x hx
      refine le_trans (hδ_le x hx) ?_
      refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => ?_
      rw [Real.norm_eq_abs]
      exact hidx_max x j
    have hlbl_neg : ∀ x ∈ l1Sphere d, lbl (-x) = negLabel (lbl x) := by
      intro x hx
      have hset_eq : maxIdxSet (-x) = maxIdxSet x := by
        ext i
        simp [maxIdxSet, hodd x hx, abs_neg]
      have hidx_eq : idx (-x) = idx x := by
        dsimp only [idx]
        congr 1
      have hval_ne : F x (idx x) ≠ 0 := by
        intro h0
        have := hidx_norm x hx
        rw [h0, abs_zero] at this
        linarith
      apply Prod.ext hidx_eq
      simp only [lbl, negLabel, hidx_eq, hodd x hx, Pi.neg_apply]
      rcases lt_trichotomy (F x (idx x)) 0 with hlt | heq | hgt
      · have h1 : ¬ (0 < F x (idx x)) := not_lt_of_ge (le_of_lt hlt)
        have h2 : 0 < -F x (idx x) := neg_pos.mpr hlt
        simp [h1, h2]
      · exact False.elim (hval_ne heq)
      · have h1 : ¬ (0 < -F x (idx x)) := not_lt_of_ge (neg_nonpos.mpr (le_of_lt hgt))
        simp [hgt, h1]
    -- Uniform continuity of `F` on compact `Σ^d` selects subdivision depth `K`
    have hunif : UniformContinuousOn F (l1Sphere d) :=
      (isCompact_l1Sphere d).uniformContinuousOn_of_continuous hcont
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨η, hη_pos, hη⟩ := hunif δ hδ_pos
    have hratio_nonneg : 0 ≤ (d : ℝ) / ((d : ℝ) + 1) := by positivity
    have hratio_lt_one : (d : ℝ) / ((d : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    obtain ⟨K, hK_lt⟩ := exists_pow_lt_of_lt_one (half_pos hη_pos) hratio_lt_one
    have hdiam_K : ((d : ℝ) / ((d : ℝ) + 1)) ^ K * 2 < η := by linarith
    have hnopp_simplex : ∀ (m : ℕ) (hm : m ≤ d) (ε : Fin m → Bool)
        (πs : Fin K → Equiv.Perm (Fin (m + 1))),
        NoOpposite (lbl ∘ baryK K (orthantSimplex d m hm ε) πs) := by
      intro m hm ε πs p q hij
      let u := baryK K (orthantSimplex d m hm ε) πs p
      let v := baryK K (orthantSimplex d m hm ε) πs q
      have hu : u ∈ l1Sphere d := baryK_orthantSimplex_mem_l1Sphere hm ε K πs p
      have hv : v ∈ l1Sphere d := baryK_orthantSimplex_mem_l1Sphere hm ε K πs q
      have hdist : dist u v < η := by
        rw [dist_eq_norm]
        exact lt_of_le_of_lt
          (baryK_diam_le hm K (by norm_num) (orthantSimplex_diam_le_two hm ε) πs p q) hdiam_K
      have hFuv : ‖F u - F v‖ < δ := by
        rw [← dist_eq_norm]
        exact hη u hu v hv hdist
      let i := idx u
      have hid_v : idx v = i := hij.symm
      have hcoord_diff : |F u i - F v i| < δ :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (F u - F v) i) hFuv
      have hui_abs : δ ≤ |F u i| := hidx_norm u hu
      have hvi_abs : δ ≤ |F v i| := hid_v ▸ hidx_norm v hv
      show (lbl u).2 = (lbl v).2
      simp only [lbl]
      change decide (0 < F u i) = decide (0 < F v (idx v))
      rw [hid_v]
      by_cases hpu : 0 < F u i <;> by_cases hpv : 0 < F v i
      · simp [hpu, hpv]
      · exfalso
        have h1 : δ ≤ F u i := by rwa [abs_of_pos hpu] at hui_abs
        have h2 : F v i ≤ -δ := by
          have : F v i ≤ 0 := le_of_not_gt hpv
          rw [abs_of_nonpos this] at hvi_abs
          linarith
        rw [abs_lt] at hcoord_diff
        linarith
      · exfalso
        have h1 : F u i ≤ -δ := by
          have : F u i ≤ 0 := le_of_not_gt hpu
          rw [abs_of_nonpos this] at hui_abs
          linarith
        have h2 : δ ≤ F v i := by rwa [abs_of_pos hpv] at hvi_abs
        rw [abs_lt] at hcoord_diff
        linarith
      · simp [hpu, hpv]
    -- Hemisphere parity count `A(m) ∈ ZMod 2` for `0 ≤ m ≤ d`
    let P_pos {j : ℕ} (τ : Fin j → (Fin (d + 1) → ℝ)) : ZMod 2 :=
      if IsAltSign true (lbl ∘ τ) then 1 else 0
    let A (m : ℕ) (hm : m ≤ d) : ZMod 2 :=
      ∑ ε : Fin m → Bool, ∑ πs : Fin K → Equiv.Perm (Fin (m + 1)),
        if IsAlt (lbl ∘ baryK K (orthantSimplex d m hm ε) πs) then 1 else 0
    have hA_zero : A 0 (Nat.zero_le d) = 1 := by
      dsimp only [A]
      let ε0 : Fin 0 → Bool := Fin.elim0
      let πs0 : Fin K → Equiv.Perm (Fin (0 + 1)) := fun _ => Equiv.refl (Fin (0 + 1))
      rw [Finset.sum_eq_single ε0]
      · rw [Finset.sum_eq_single πs0]
        · let L0 := lbl ∘ baryK K (orthantSimplex d 0 (Nat.zero_le d) ε0) πs0
          have halt0 : IsAlt L0 := by
            cases hb : (L0 0).2
            · right
              refine ⟨Equiv.refl (Fin (0 + 1)), fun a b hab => ?_, fun r => ?_⟩
              · exfalso
                have ha := a.isLt
                have hb' := b.isLt
                have hlt : a.val < b.val := Fin.lt_def.mp hab
                omega
              · have hr0 : r = 0 := Fin.ext (by have := r.isLt; omega)
                rw [hr0]; simpa using hb
            · left
              refine ⟨Equiv.refl (Fin (0 + 1)), fun a b hab => ?_, fun r => ?_⟩
              · exfalso
                have ha := a.isLt
                have hb' := b.isLt
                have hlt : a.val < b.val := Fin.lt_def.mp hab
                omega
              · have hr0 : r = 0 := Fin.ext (by have := r.isLt; omega)
                rw [hr0]; simpa using hb
          change (if IsAlt L0 then (1 : ZMod 2) else 0) = 1
          simp only [halt0, ↓reduceIte]
        · intro πs _ hne
          exfalso
          apply hne
          funext k
          ext x
          have h1 := (πs k x).isLt
          have h2 := x.isLt
          dsimp [πs0]
          omega
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro ε _ hne
        exfalso
        exact hne (funext fun x => Fin.elim0 x)
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hA_step : ∀ (m : ℕ) (hm1 : m + 1 ≤ d),
        A (m + 1) hm1 = A m (le_trans (Nat.le_succ m) hm1) := by
      intro m hm1
      let hm : m ≤ d := le_trans (Nat.le_succ m) hm1
      have hpar : ∀ (ε : Fin (m + 1) → Bool) (πs : Fin K → Equiv.Perm (Fin (m + 2))),
          (if IsAlt (lbl ∘ baryK K (orthantSimplex d (m + 1) hm1 ε) πs) then (1 : ZMod 2) else 0) =
            ∑ t : Fin (m + 2),
              P_pos (baryK K (orthantSimplex d (m + 1) hm1 ε) πs ∘ t.succAbove) := by
        intro ε πs
        symm
        exact simplex_facet_parity (Nat.succ_pos m)
          (lbl ∘ baryK K (orthantSimplex d (m + 1) hm1 ε) πs) (hnopp_simplex (m + 1) hm1 ε πs)
      dsimp only [A]
      simp_rw [hpar, baryK_boundary_sum P_pos K]
      rw [Finset.sum_comm]
      rw [Fin.sum_univ_castSucc (f := fun k : Fin (m + 2) =>
        ∑ ε : Fin (m + 1) → Bool, ∑ ρs : Fin K → Equiv.Perm (Fin (m + 1)),
          P_pos (baryK K (orthantSimplex d (m + 1) hm1 ε ∘ k.succAbove) ρs))]
      have hint_zero : ∀ u : Fin (m + 1),
          ∑ ε : Fin (m + 1) → Bool, ∑ ρs : Fin K → Equiv.Perm (Fin (m + 1)),
            P_pos (baryK K (orthantSimplex d (m + 1) hm1 ε ∘ (u.castSucc).succAbove) ρs) = 0 := by
        intro u
        refine sum_zmod2_eq_zero_of_involution _ (fun ε => Function.update ε u (!ε u)) ?_ ?_ ?_
        · intro ε
          funext v
          by_cases hvu : v = u
          · subst hvu
            rw [Function.update_self, Function.update_self, Bool.not_not]
          · rw [Function.update_of_ne hvu, Function.update_of_ne hvu]
        · intro ε h
          have h1 := congrFun h u
          simp at h1
        · intro ε
          simp only [orthantSimplex_del_castSucc_update]
      simp only [hint_zero, Finset.sum_const_zero, zero_add]
      rw [← Equiv.sum_comp (snocEquiv Bool m), Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, snocEquiv, Equiv.coe_fn_mk]
      rw [Finset.sum_add_distrib]
      let flipEquiv : (Fin m → Bool) ≃ (Fin m → Bool) :=
        { toFun := fun ε₀ v => !ε₀ v
          invFun := fun ε₀ v => !ε₀ v
          left_inv := fun ε₀ => by funext v; simp
          right_inv := fun ε₀ => by funext v; simp }
      rw [← Equiv.sum_comp flipEquiv (g := fun ε₀ : Fin m → Bool =>
        ∑ ρs : Fin K → Equiv.Perm (Fin (m + 1)),
          P_pos (baryK K (orthantSimplex d (m + 1) hm1 (Fin.snoc ε₀ false) ∘
            (Fin.last (m + 1)).succAbove) ρs))]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ε₀ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ρs _ => ?_
      simp only [flipEquiv, Equiv.coe_fn_mk, orthantSimplex_del_last_true,
        orthantSimplex_del_last_false, baryK_neg]
      let τ := baryK K (orthantSimplex d m hm ε₀) ρs
      have hneg_lbl : lbl ∘ (-τ) = negLabel ∘ (lbl ∘ τ) := by
        funext r
        exact hlbl_neg (τ r) (baryK_orthantSimplex_mem_l1Sphere hm ε₀ K ρs r)
      have hP_neg : P_pos (-τ) = if IsAltSign false (lbl ∘ τ) then 1 else 0 := by
        dsimp only [P_pos]
        have hiff : IsAltSign true (lbl ∘ (-τ)) ↔ IsAltSign false (lbl ∘ τ) := by
          rw [hneg_lbl, isAltSign_negLabel]
          rfl
        simp [hiff]
      change P_pos τ + P_pos (-τ) = if IsAlt (lbl ∘ τ) then 1 else 0
      rw [hP_neg]
      dsimp only [P_pos, IsAlt]
      have hnot_both := not_isAltSign_true_and_false (Nat.succ_pos m) (lbl ∘ τ)
      by_cases ht : IsAltSign true (lbl ∘ τ) <;> by_cases hf : IsAltSign false (lbl ∘ τ)
      · exact False.elim (hnot_both ⟨ht, hf⟩)
      · simp [ht, hf]
      · simp [ht, hf]
      · simp [ht, hf]
    have hA_all : ∀ (m : ℕ) (hm : m ≤ d), A m hm = 1 := by
      intro m
      induction m with
      | zero => intro _; exact hA_zero
      | succ m ih =>
        intro hm1
        rw [hA_step m hm1]
        exact ih (le_trans (Nat.le_succ m) hm1)
    have hAd : A d (le_refl d) = 1 := hA_all d (le_refl d)
    have hAd_zero : A d (le_refl d) = 0 := by
      dsimp only [A]
      refine Finset.sum_eq_zero fun ε _ => Finset.sum_eq_zero fun πs _ => ?_
      have hnotAlt : ¬ IsAlt (lbl ∘ baryK K (orthantSimplex d d (le_refl d) ε) πs) := by
        have hno_sm : ∀ b : Bool,
            ¬ IsAltSign b (lbl ∘ baryK K (orthantSimplex d d (le_refl d) ε) πs) := by
          rintro b ⟨π, hmono, _⟩
          have hcard := Fintype.card_le_of_injective _ hmono.injective
          simp only [Fintype.card_fin] at hcard
          omega
        rintro (ht | hf)
        · exact hno_sm true ht
        · exact hno_sm false hf
      simp only [hnotAlt, ↓reduceIte]
    rw [hAd_zero] at hAd
    exact zero_ne_one hAd

/-! ### Part 3: Piecewise-Sign Cell Averages and Lemma I.1 (`balancing_ordered_columns`) -/

private noncomputable def realSign (r : ℝ) : ℝ :=
  if 0 < r then 1 else if r < 0 then -1 else 0

private lemma realSign_neg (r : ℝ) : realSign (-r) = -realSign r := by
  dsimp only [realSign]
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · have h1 : ¬ (0 < r) := not_lt_of_ge (le_of_lt hlt)
    have h2 : 0 < -r := neg_pos.mpr hlt
    simp [h1, hlt, h2]
  · simp
  · have h1 : ¬ (0 < -r) := not_lt_of_ge (neg_nonpos.mpr (le_of_lt hgt))
    have h2 : -r < 0 := neg_lt_zero.mpr hgt
    simp [hgt, h1, h2]

private lemma abs_realSign_le_one (r : ℝ) : |realSign r| ≤ 1 := by
  dsimp only [realSign]
  split_ifs <;> norm_num

private lemma realSign_eq_one_or_neg_one {r : ℝ} (hr : r ≠ 0) :
    realSign r = 1 ∨ realSign r = -1 := by
  dsimp only [realSign]
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · right
    have hnot : ¬ (0 < r) := not_lt_of_ge (le_of_lt hlt)
    simp [hnot, hlt]
  · left
    simp [hgt]

/-- Cumulative dividing points `0 = t_0 ≤ t_1 ≤ ... ≤ t_{d+1}` on `[0, m]`. -/
private def cutPoint (d m : ℕ) (x : Fin (d + 1) → ℝ) (r : Fin (d + 2)) : ℝ :=
  (m : ℝ) * ∑ k ∈ Finset.filter (fun k : Fin (d + 1) => k.val < r.val) Finset.univ, |x k|

private lemma cutPoint_neg (d m : ℕ) (x : Fin (d + 1) → ℝ) (r : Fin (d + 2)) :
    cutPoint d m (-x) r = cutPoint d m x r := by
  simp [cutPoint, abs_neg]

private lemma cutPoint_zero (d m : ℕ) (x : Fin (d + 1) → ℝ) :
    cutPoint d m x 0 = 0 := by
  simp [cutPoint]

private lemma cutPoint_last {d m : ℕ} {x : Fin (d + 1) → ℝ} (hx : x ∈ l1Sphere d) :
    cutPoint d m x (Fin.last (d + 1)) = (m : ℝ) := by
  have hfilt : Finset.filter (fun k : Fin (d + 1) => k.val < (Fin.last (d + 1)).val) Finset.univ =
      Finset.univ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, iff_true]
    exact k.isLt
  simp only [cutPoint, hfilt]
  rw [hx, mul_one]

private lemma cutPoint_succ_sub_castSucc (d m : ℕ) (x : Fin (d + 1) → ℝ) (k : Fin (d + 1)) :
    cutPoint d m x k.succ - cutPoint d m x k.castSucc = (m : ℝ) * |x k| := by
  let s₁ := Finset.filter (fun q : Fin (d + 1) => q.val < k.val) Finset.univ
  let s₂ := Finset.filter (fun q : Fin (d + 1) => q.val < k.val + 1) Finset.univ
  have hk_not : k ∉ s₁ := by simp [s₁]
  have hs₂ : s₂ = insert k s₁ := by
    ext q
    simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]
    omega
  change (m : ℝ) * (∑ q ∈ s₂, |x q|) - (m : ℝ) * (∑ q ∈ s₁, |x q|) = (m : ℝ) * |x k|
  rw [hs₂, Finset.sum_insert hk_not]
  ring

private lemma cutPoint_mono (d m : ℕ) (x : Fin (d + 1) → ℝ) :
    Monotone (cutPoint d m x) := by
  intro r₁ r₂ hr
  have hr_val : r₁.val ≤ r₂.val := Fin.le_def.mp hr
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => abs_nonneg (x q))
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  exact lt_of_lt_of_le hq hr_val

private lemma continuous_sum_finset {X α : Type*} [TopologicalSpace X]
    (s : Finset α) (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x => ∑ a ∈ s, f a x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

private lemma continuous_cutPoint (d m : ℕ) (r : Fin (d + 2)) :
    Continuous (fun x : Fin (d + 1) → ℝ => cutPoint d m x r) := by
  unfold cutPoint
  exact continuous_const.mul
    (continuous_sum_finset (X := Fin (d + 1) → ℝ)
      (Finset.filter (fun k : Fin (d + 1) => k.val < r.val) Finset.univ)
      (fun k x => |x k|) (fun k _ => (continuous_apply k).abs))

/-- Dividing point `t_r` clamped to the `j`-th unit cell `[j, j + 1]`. -/
private def clampedCut (d m : ℕ) (x : Fin (d + 1) → ℝ) (j : Fin m) (r : Fin (d + 2)) : ℝ :=
  min ((j.val : ℝ) + 1) (max (j.val : ℝ) (cutPoint d m x r))

private lemma clampedCut_neg (d m : ℕ) (x : Fin (d + 1) → ℝ) (j : Fin m) (r : Fin (d + 2)) :
    clampedCut d m (-x) j r = clampedCut d m x j r := by
  simp [clampedCut, cutPoint_neg]

private lemma continuous_clampedCut (d m : ℕ) (j : Fin m) (r : Fin (d + 2)) :
    Continuous (fun x : Fin (d + 1) → ℝ => clampedCut d m x j r) :=
  continuous_const.min (continuous_const.max (continuous_cutPoint d m r))

private lemma clampedCut_mono (d m : ℕ) (x : Fin (d + 1) → ℝ) (j : Fin m) :
    Monotone (clampedCut d m x j) := by
  intro r₁ r₂ hr
  exact min_le_min_left _ (max_le_max_left _ (cutPoint_mono d m x hr))

private lemma clamp_sub_le (u v a b : ℝ) (hab : a ≤ b) :
    min v (max u b) - min v (max u a) ≤ b - a := by
  rcases min_cases v (max u b) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases min_cases v (max u a) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases max_cases u b with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases max_cases u a with ⟨_, _⟩ | ⟨_, _⟩ <;>
    linarith

private lemma clampedCut_diff_nonneg (d m : ℕ) (x : Fin (d + 1) → ℝ) (j : Fin m)
    (k : Fin (d + 1)) :
    0 ≤ clampedCut d m x j k.succ - clampedCut d m x j k.castSucc :=
  sub_nonneg.mpr (clampedCut_mono d m x j (le_of_lt Fin.castSucc_lt_succ))

private lemma clampedCut_diff_le (d m : ℕ) (x : Fin (d + 1) → ℝ) (j : Fin m)
    (k : Fin (d + 1)) :
    clampedCut d m x j k.succ - clampedCut d m x j k.castSucc ≤ (m : ℝ) * |x k| := by
  have hab : cutPoint d m x k.castSucc ≤ cutPoint d m x k.succ :=
    cutPoint_mono d m x (le_of_lt Fin.castSucc_lt_succ)
  calc clampedCut d m x j k.succ - clampedCut d m x j k.castSucc
      ≤ cutPoint d m x k.succ - cutPoint d m x k.castSucc :=
        clamp_sub_le _ _ _ _ hab
    _ = (m : ℝ) * |x k| := cutPoint_succ_sub_castSucc d m x k

private lemma fin_telescope_sum {n : ℕ} (g : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, (g k.succ - g k.castSucc) = g (Fin.last n) - g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (g ∘ Fin.castSucc)
    simp only [Function.comp_apply, Fin.castSucc_zero] at hih
    have hstep1 : ∀ k : Fin n, (k.succ).castSucc = (k.castSucc).succ := fun _ => rfl
    have hstep2 : (Fin.last n).castSucc = (Fin.last n).castSucc := rfl
    simp_rw [← hstep1]
    rw [hih]
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [hlast]
    ring

private lemma sum_clampedCut_diff {d m : ℕ} {x : Fin (d + 1) → ℝ} (hx : x ∈ l1Sphere d)
    (j : Fin m) :
    ∑ k : Fin (d + 1), (clampedCut d m x j k.succ - clampedCut d m x j k.castSucc) = 1 := by
  rw [fin_telescope_sum]
  have hj_nonneg : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
  have hj1_le_m : (j.val : ℝ) + 1 ≤ (m : ℝ) := by
    have : j.val + 1 ≤ m := j.isLt
    exact_mod_cast this
  have h0 : clampedCut d m x j 0 = (j.val : ℝ) := by
    simp only [clampedCut, cutPoint_zero]
    rw [max_eq_left hj_nonneg, min_eq_right (by linarith)]
  have hlast : clampedCut d m x j (Fin.last (d + 1)) = (j.val : ℝ) + 1 := by
    simp only [clampedCut, cutPoint_last hx]
    rw [max_eq_right (by linarith), min_eq_left hj1_le_m]
  rw [hlast, h0]
  ring

/-- Signed contribution of segment `k` to unit cell `j`. -/
private noncomputable def segContrib (d m : ℕ) (x : Fin (d + 1) → ℝ) (j : Fin m)
    (k : Fin (d + 1)) : ℝ :=
  realSign (x k) * (clampedCut d m x j k.succ - clampedCut d m x j k.castSucc)

/-- Signed integral `z_j(x)` on unit cell `[j, j + 1]`. -/
private noncomputable def cellZ (d m : ℕ) (x : Fin (d + 1) → ℝ) (j : Fin m) : ℝ :=
  ∑ k : Fin (d + 1), segContrib d m x j k

/-- Vector-valued column balance map `F(x) = A z(x) : ℝ^d`. -/
private noncomputable def colBalanceMap {d m : ℕ} (A : Fin d → Fin m → ℝ)
    (x : Fin (d + 1) → ℝ) : Fin d → ℝ :=
  fun i => ∑ j : Fin m, A i j * cellZ d m x j

private lemma continuous_segContrib (d m : ℕ) (j : Fin m) (k : Fin (d + 1)) :
    Continuous (fun x : Fin (d + 1) → ℝ => segContrib d m x j k) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hdiff_cont : Continuous (fun x : Fin (d + 1) → ℝ =>
      clampedCut d m x j k.succ - clampedCut d m x j k.castSucc) :=
    (continuous_clampedCut d m j k.succ).sub (continuous_clampedCut d m j k.castSucc)
  rcases lt_trichotomy (x₀ k) 0 with hlt | hzero | hgt
  · have hopen : IsOpen { x : Fin (d + 1) → ℝ | x k < 0 } :=
      isOpen_lt (continuous_apply k) continuous_const
    have hmem : { x : Fin (d + 1) → ℝ | x k < 0 } ∈ nhds x₀ := hopen.mem_nhds hlt
    have hloc : (fun x => (-1 : ℝ) *
        (clampedCut d m x j k.succ - clampedCut d m x j k.castSucc)) =ᶠ[nhds x₀]
        (fun x => segContrib d m x j k) := by
      filter_upwards [hmem] with x hx
      have hnot : ¬ (0 < x k) := not_lt_of_ge (le_of_lt hx)
      simp [segContrib, realSign, hnot, hx]
    exact (continuous_const.mul hdiff_cont).continuousAt.congr hloc
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    refine ⟨ε / ((m : ℝ) + 1), div_pos hε hm1_pos, fun x hx => ?_⟩
    have hx₀_zero : segContrib d m x₀ j k = 0 := by
      simp [segContrib, realSign, hzero]
    rw [hx₀_zero, Real.dist_eq, sub_zero]
    have hxk_lt : |x k| < ε / ((m : ℝ) + 1) := by
      have h1 : |x k - x₀ k| ≤ ‖x - x₀‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - x₀) k
      rw [hzero, sub_zero] at h1
      rw [dist_eq_norm] at hx
      exact lt_of_le_of_lt h1 hx
    have hdiff_abs :
        |clampedCut d m x j k.succ - clampedCut d m x j k.castSucc| ≤ (m : ℝ) * |x k| := by
      rw [abs_of_nonneg (clampedCut_diff_nonneg d m x j k)]
      exact clampedCut_diff_le d m x j k
    calc |segContrib d m x j k|
        = |realSign (x k)| * |clampedCut d m x j k.succ - clampedCut d m x j k.castSucc| :=
          abs_mul _ _
      _ ≤ 1 * ((m : ℝ) * |x k|) :=
          mul_le_mul (abs_realSign_le_one _) hdiff_abs (abs_nonneg _) zero_le_one
      _ ≤ ((m : ℝ) + 1) * |x k| := by
          have := abs_nonneg (x k)
          nlinarith
      _ < ((m : ℝ) + 1) * (ε / ((m : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left hxk_lt hm1_pos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hm1_pos)
  · have hopen : IsOpen { x : Fin (d + 1) → ℝ | 0 < x k } :=
      isOpen_lt continuous_const (continuous_apply k)
    have hmem : { x : Fin (d + 1) → ℝ | 0 < x k } ∈ nhds x₀ := hopen.mem_nhds hgt
    have hloc : (fun x => (1 : ℝ) *
        (clampedCut d m x j k.succ - clampedCut d m x j k.castSucc)) =ᶠ[nhds x₀]
        (fun x => segContrib d m x j k) := by
      filter_upwards [hmem] with x hx
      simp [segContrib, realSign, hx]
    exact (continuous_const.mul hdiff_cont).continuousAt.congr hloc

private lemma continuous_cellZ (d m : ℕ) (j : Fin m) :
    Continuous (fun x : Fin (d + 1) → ℝ => cellZ d m x j) :=
  continuous_sum_finset _ _ (fun k _ => continuous_segContrib d m j k)

private lemma continuous_colBalanceMap {d m : ℕ} (A : Fin d → Fin m → ℝ) :
    Continuous (colBalanceMap A) := by
  unfold colBalanceMap
  exact continuous_pi fun i =>
    continuous_sum_finset _ _ (fun j _ =>
      (continuous_const : Continuous (fun _ : Fin (d + 1) → ℝ => A i j)).mul
        (continuous_cellZ d m j))

private lemma cellZ_neg (d m : ℕ) (x : Fin (d + 1) → ℝ) (j : Fin m) :
    cellZ d m (-x) j = -cellZ d m x j := by
  simp only [cellZ, segContrib, Pi.neg_apply, realSign_neg, clampedCut_neg, neg_mul,
    Finset.sum_neg_distrib]

private lemma colBalanceMap_neg {d m : ℕ} (A : Fin d → Fin m → ℝ) (x : Fin (d + 1) → ℝ) :
    colBalanceMap A (-x) = -colBalanceMap A x := by
  funext i
  simp [colBalanceMap, cellZ_neg, mul_neg, Finset.sum_neg_distrib]

private lemma cellZ_mem_Icc {d m : ℕ} {x : Fin (d + 1) → ℝ} (hx : x ∈ l1Sphere d) (j : Fin m) :
    cellZ d m x j ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc, ← abs_le]
  calc |cellZ d m x j|
      ≤ ∑ k : Fin (d + 1), |segContrib d m x j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (d + 1), (clampedCut d m x j k.succ - clampedCut d m x j k.castSucc) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [segContrib, abs_mul, abs_of_nonneg (clampedCut_diff_nonneg d m x j k)]
        calc |realSign (x k)| * (clampedCut d m x j k.succ - clampedCut d m x j k.castSucc)
            ≤ 1 * (clampedCut d m x j k.succ - clampedCut d m x j k.castSucc) :=
              mul_le_mul_of_nonneg_right (abs_realSign_le_one _)
                (clampedCut_diff_nonneg d m x j k)
          _ = clampedCut d m x j k.succ - clampedCut d m x j k.castSucc := one_mul _
    _ = 1 := sum_clampedCut_diff hx j

/-- At most `d` marked cells: for each interior dividing point `u = t_r` (`1 ≤ r ≤ d`) with
`0 < u < m`, mark the unique cell `j : Fin m` containing `u` in `[j, j + 1)`. -/
private noncomputable def markedPositions (d m : ℕ) (x : Fin (d + 1) → ℝ) : Finset (Fin m) :=
  (Finset.univ : Finset (Fin d)).biUnion fun i =>
    let u := cutPoint d m x (Fin.succ i).castSucc
    if 0 < u ∧ u < (m : ℝ) then
      Finset.filter (fun j : Fin m => (j.val : ℝ) ≤ u ∧ u < (j.val : ℝ) + 1) Finset.univ
    else ∅

private lemma markedPositions_card_le (d m : ℕ) (x : Fin (d + 1) → ℝ) :
    (markedPositions d m x).card ≤ d := by
  calc (markedPositions d m x).card
      ≤ ∑ i ∈ (Finset.univ : Finset (Fin d)),
          (let u := cutPoint d m x (Fin.succ i).castSucc
           if 0 < u ∧ u < (m : ℝ) then
             Finset.filter (fun j : Fin m => (j.val : ℝ) ≤ u ∧ u < (j.val : ℝ) + 1) Finset.univ
           else ∅).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin d)), 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        dsimp only
        split_ifs
        · refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
          have h1 := (Finset.mem_filter.mp hj₁).2
          have h2 := (Finset.mem_filter.mp hj₂).2
          have hlt1 : (j₁.val : ℝ) < ((j₂.val + 1 : ℕ) : ℝ) := by push_cast; linarith
          have hlt2 : (j₂.val : ℝ) < ((j₁.val + 1 : ℕ) : ℝ) := by push_cast; linarith
          have hn1 : j₁.val < j₂.val + 1 := Nat.cast_lt.mp hlt1
          have hn2 : j₂.val < j₁.val + 1 := Nat.cast_lt.mp hlt2
          exact Fin.ext (by omega)
        · simp
    _ = d := by simp

private lemma common_sign_on_unmarked_run {d m : ℕ} {x : Fin (d + 1) → ℝ}
    (hx : x ∈ l1Sphere d) {j₁ j₂ : Fin m} (hj₁₂ : j₁ ≤ j₂)
    (hunmarked : ∀ j : Fin m, j₁ ≤ j → j ≤ j₂ → j ∉ markedPositions d m x) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ j : Fin m, j₁ ≤ j → j ≤ j₂ → cellZ d m x j = s := by
  have hj₁₂_real : (j₁.val : ℝ) ≤ (j₂.val : ℝ) :=
    Nat.cast_le.mpr (Fin.le_def.mp hj₁₂)
  have hj₂_le_m : (j₂.val : ℝ) + 1 ≤ (m : ℝ) := by
    have : j₂.val + 1 ≤ m := j₂.isLt
    exact_mod_cast this
  -- Claim A: no cut point `t_r` falls strictly inside `(j₁, j₂ + 1)`
  have hno_cut : ∀ r : Fin (d + 2),
      ¬ ((j₁.val : ℝ) < cutPoint d m x r ∧ cutPoint d m x r < (j₂.val : ℝ) + 1) := by
    intro r ⟨hgt, hlt⟩
    by_cases hr0 : r = 0
    · subst hr0
      rw [cutPoint_zero] at hgt
      linarith [Nat.cast_nonneg (α := ℝ) j₁.val]
    · by_cases hrl : r = Fin.last (d + 1)
      · subst hrl
        rw [cutPoint_last hx] at hlt
        linarith
      · have hr_pos : 1 ≤ r.val := Nat.one_le_iff_ne_zero.mpr (fun h => hr0 (Fin.ext h))
        have hr_lt : r.val < d + 1 := lt_of_le_of_ne (Nat.le_of_lt_succ r.isLt)
          (fun h => hrl (Fin.ext h))
        let i : Fin d := ⟨r.val - 1, by omega⟩
        have hri : (Fin.succ i).castSucc = r := Fin.ext (by change (r.val - 1) + 1 = r.val; omega)
        let u := cutPoint d m x (Fin.succ i).castSucc
        have hu_eq : u = cutPoint d m x r := by dsimp only [u]; rw [hri]
        have hu_pos : 0 < u := lt_of_le_of_lt (Nat.cast_nonneg j₁.val) (hu_eq ▸ hgt)
        have hu_lt_m : u < (m : ℝ) := lt_of_lt_of_le (hu_eq ▸ hlt) hj₂_le_m
        let q : ℕ := ⌊u⌋₊
        have hq_le_u : (q : ℝ) ≤ u := Nat.floor_le (le_of_lt hu_pos)
        have hu_lt_q1 : u < (q : ℝ) + 1 := Nat.lt_floor_add_one u
        have hj₁_le_q : j₁.val ≤ q := by
          have h1 : (j₁.val : ℝ) < ((q + 1 : ℕ) : ℝ) := by
            push_cast; linarith [hu_eq ▸ hgt]
          have h2 : j₁.val < q + 1 := Nat.cast_lt.mp h1
          omega
        have hq_le_j₂ : q ≤ j₂.val := by
          have h1 : (q : ℝ) < ((j₂.val + 1 : ℕ) : ℝ) := by
            push_cast; linarith [hu_eq ▸ hlt]
          have h2 : q < j₂.val + 1 := Nat.cast_lt.mp h1
          omega
        let jq : Fin m := ⟨q, lt_of_le_of_lt hq_le_j₂ j₂.isLt⟩
        have hjq_mem : jq ∈ markedPositions d m x := by
          simp only [markedPositions, Finset.mem_biUnion, Finset.mem_univ, true_and]
          refine ⟨i, ?_⟩
          have hcond : 0 < u ∧ u < (m : ℝ) := ⟨hu_pos, hu_lt_m⟩
          change jq ∈ (if 0 < u ∧ u < (m : ℝ) then
            Finset.filter (fun j : Fin m => (j.val : ℝ) ≤ u ∧ u < (j.val : ℝ) + 1) Finset.univ
            else ∅)
          simp only [hcond, and_self, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hq_le_u, hu_lt_q1⟩
        exact hunmarked jq (Fin.le_def.mpr hj₁_le_q) (Fin.le_def.mpr hq_le_j₂) hjq_mem
  -- Claim B: find the single segment `k*` spanning `[j₁, j₂ + 1]`
  let S := Finset.filter (fun r : Fin (d + 2) => cutPoint d m x r ≤ (j₁.val : ℝ)) Finset.univ
  have hS_ne : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ?_⟩⟩
    rw [cutPoint_zero]
    exact Nat.cast_nonneg j₁.val
  let r_star : Fin (d + 2) := S.max' hS_ne
  have hr_star_le : cutPoint d m x r_star ≤ (j₁.val : ℝ) :=
    (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hr_star_ne_last : r_star ≠ Fin.last (d + 1) := by
    intro h
    rw [h, cutPoint_last hx] at hr_star_le
    linarith
  have hr_star_lt : r_star.val < d + 1 :=
    lt_of_le_of_ne (Nat.le_of_lt_succ r_star.isLt) (fun h => hr_star_ne_last (Fin.ext h))
  let k_star : Fin (d + 1) := ⟨r_star.val, hr_star_lt⟩
  have hk_cast : k_star.castSucc = r_star := rfl
  have hk_succ_not_S : k_star.succ ∉ S := by
    intro hmem
    have hle : k_star.succ ≤ r_star := Finset.le_max' S k_star.succ hmem
    rw [← hk_cast] at hle
    exact not_lt_of_ge hle Fin.castSucc_lt_succ
  have hk_succ_gt_j₁ : (j₁.val : ℝ) < cutPoint d m x k_star.succ := by
    by_contra hnot
    push Not at hnot
    exact hk_succ_not_S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
  have hk_succ_ge_j₂ : (j₂.val : ℝ) + 1 ≤ cutPoint d m x k_star.succ := by
    by_contra hnot
    push Not at hnot
    exact hno_cut k_star.succ ⟨hk_succ_gt_j₁, hnot⟩
  -- Claim C: `x k_star ≠ 0` and `cellZ d m x j = realSign (x k_star)` for every `j ∈ [j₁, j₂]`
  have hxk_ne : x k_star ≠ 0 := by
    intro h0
    have hlen := cutPoint_succ_sub_castSucc d m x k_star
    rw [h0, abs_zero, mul_zero, hk_cast] at hlen
    linarith
  refine ⟨realSign (x k_star), realSign_eq_one_or_neg_one hxk_ne, fun j hj1 hj2 => ?_⟩
  have hj1_real : (j₁.val : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr (Fin.le_def.mp hj1)
  have hj2_real : (j.val : ℝ) ≤ (j₂.val : ℝ) := Nat.cast_le.mpr (Fin.le_def.mp hj2)
  dsimp only [cellZ]
  rw [Finset.sum_eq_single k_star]
  · simp only [segContrib]
    have hc1 : clampedCut d m x j k_star.castSucc = (j.val : ℝ) := by
      simp only [clampedCut, hk_cast]
      rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    have hc2 : clampedCut d m x j k_star.succ = (j.val : ℝ) + 1 := by
      simp only [clampedCut]
      rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    rw [hc1, hc2]
    ring
  · intro k _ hkne
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · have hle_succ : k.succ ≤ k_star.castSucc :=
        Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))
      have ht_succ : cutPoint d m x k.succ ≤ (j.val : ℝ) :=
        le_trans (cutPoint_mono d m x hle_succ) (le_trans (hk_cast ▸ hr_star_le) hj1_real)
      have ht_cast : cutPoint d m x k.castSucc ≤ (j.val : ℝ) :=
        le_trans (cutPoint_mono d m x (le_of_lt Fin.castSucc_lt_succ)) ht_succ
      have hc1 : clampedCut d m x j k.castSucc = (j.val : ℝ) := by
        simp only [clampedCut]; rw [max_eq_left ht_cast, min_eq_right (by linarith)]
      have hc2 : clampedCut d m x j k.succ = (j.val : ℝ) := by
        simp only [clampedCut]; rw [max_eq_left ht_succ, min_eq_right (by linarith)]
      simp [segContrib, hc1, hc2]
    · have hle_cast : k_star.succ ≤ k.castSucc :=
        Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hgt))
      have ht_cast : (j.val : ℝ) + 1 ≤ cutPoint d m x k.castSucc :=
        le_trans (by linarith) (le_trans hk_succ_ge_j₂ (cutPoint_mono d m x hle_cast))
      have ht_succ : (j.val : ℝ) + 1 ≤ cutPoint d m x k.succ :=
        le_trans ht_cast (cutPoint_mono d m x (le_of_lt Fin.castSucc_lt_succ))
      have hc1 : clampedCut d m x j k.castSucc = (j.val : ℝ) + 1 := by
        simp only [clampedCut]; rw [max_eq_right (by linarith), min_eq_left ht_cast]
      have hc2 : clampedCut d m x j k.succ = (j.val : ℝ) + 1 := by
        simp only [clampedCut]; rw [max_eq_right (by linarith), min_eq_left ht_succ]
      simp [segContrib, hc1, hc2]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- **Lemma I.1 (`res:I.1`: Balancing ordered columns)** (Appendix I, p. 69, lines 3323–3366):
Let `A` be a real `d`-by-`m` matrix with columns in a prescribed order. There exist a vector
`z ∈ [-1, 1]^m` with `A z = 0` and a set `marked` of at most `d` positions such that `z j ∈ {1, -1}`
at every unmarked position `j ∉ marked` and `z` is constant (`+1` or `-1`) on every consecutive
run of unmarked positions. -/
theorem balancing_ordered_columns {d m : ℕ} (A : Fin d → Fin m → ℝ) :
    ∃ (z : Fin m → ℝ) (marked : Finset (Fin m)),
      (∀ j : Fin m, z j ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ i : Fin d, ∑ j : Fin m, A i j * z j = 0) ∧
      marked.card ≤ d ∧
      (∀ j : Fin m, j ∉ marked → z j = 1 ∨ z j = -1) ∧
      (∀ j₁ j₂ : Fin m, j₁ ≤ j₂ →
        (∀ j : Fin m, j₁ ≤ j → j ≤ j₂ → j ∉ marked) → z j₁ = z j₂) := by
  rcases Nat.eq_zero_or_pos d with rfl | _hd
  · refine ⟨fun _ => 1, ∅, fun _ => ⟨by norm_num, by norm_num⟩, fun i => Fin.elim0 i,
      by simp, fun _ _ => Or.inl rfl, fun _ _ _ _ => rfl⟩
  · rcases Nat.eq_zero_or_pos m with rfl | _hm
    · refine ⟨Fin.elim0, ∅, fun j => Fin.elim0 j, fun _ => by simp, Nat.zero_le _,
        fun j => Fin.elim0 j, fun j₁ => Fin.elim0 j₁⟩
    · obtain ⟨x, hx_mem, hx_zero⟩ := borsuk_ulam_l1Sphere (d := d) (F := colBalanceMap A)
        (continuous_colBalanceMap A).continuousOn
        (fun x _ => colBalanceMap_neg A x)
      refine ⟨cellZ d m x, markedPositions d m x, fun j => cellZ_mem_Icc hx_mem j, ?_,
        markedPositions_card_le d m x, ?_, ?_⟩
      · intro i
        exact congrFun hx_zero i
      · intro j hj
        obtain ⟨s, hs, hrun⟩ := common_sign_on_unmarked_run hx_mem (le_refl j)
          (fun j' hj1 hj2 => by
            have : j' = j := le_antisymm hj2 hj1
            rwa [this])
        rw [hrun j (le_refl j) (le_refl j)]
        exact hs
      · intro j₁ j₂ hj₁₂ hunm
        obtain ⟨s, _, hrun⟩ := common_sign_on_unmarked_run hx_mem hj₁₂ hunm
        rw [hrun j₁ (le_refl j₁) hj₁₂, hrun j₂ hj₁₂ (le_refl j₂)]

/-! ### Corollaries for Lemma A.6 (`Rounding on a private grid`) -/

/-- Run-constant sign form of Lemma I.1: on every consecutive run `[j₁, j₂]` of unmarked positions,
there is a single sign `s ∈ {1, -1}` such that `z j = s` throughout the run. -/
theorem balancing_ordered_columns_runs {d m : ℕ} (A : Fin d → Fin m → ℝ) :
    ∃ (z : Fin m → ℝ) (marked : Finset (Fin m)),
      (∀ j : Fin m, z j ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ i : Fin d, ∑ j : Fin m, A i j * z j = 0) ∧
      marked.card ≤ d ∧
      (∀ j₁ j₂ : Fin m, j₁ ≤ j₂ →
        (∀ j : Fin m, j₁ ≤ j → j ≤ j₂ → j ∉ marked) →
        ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ j : Fin m, j₁ ≤ j → j ≤ j₂ → z j = s) := by
  obtain ⟨z, marked, hz_mem, hAz, hcard, hsign, hconst⟩ := balancing_ordered_columns A
  refine ⟨z, marked, hz_mem, hAz, hcard, fun j₁ j₂ hj₁₂ hunm => ?_⟩
  refine ⟨z j₁, hsign j₁ (hunm j₁ (le_refl j₁) hj₁₂), fun j hj1 hj2 => ?_⟩
  exact (hconst j₁ j hj1 (fun j' h1 h2 => hunm j' h1 (le_trans h2 hj2))).symm

/-- Column-vector linear combination form of Lemma I.1: given `m` ordered vectors
`cols : Fin m → (Fin d → ℝ)`, there exist `z : Fin m → ℝ` and `marked : Finset (Fin m)` with
`∑ j, z j • cols j = 0`, `marked.card ≤ d`, and constant `±1` value on unmarked runs. -/
theorem balancing_ordered_column_vecs {d m : ℕ} (cols : Fin m → (Fin d → ℝ)) :
    ∃ (z : Fin m → ℝ) (marked : Finset (Fin m)),
      (∀ j : Fin m, z j ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∑ j : Fin m, z j • cols j) = 0 ∧
      marked.card ≤ d ∧
      (∀ j : Fin m, j ∉ marked → z j = 1 ∨ z j = -1) ∧
      (∀ j₁ j₂ : Fin m, j₁ ≤ j₂ →
        (∀ j : Fin m, j₁ ≤ j → j ≤ j₂ → j ∉ marked) → z j₁ = z j₂) := by
  obtain ⟨z, marked, hz_mem, hAz, hcard, hsign, hconst⟩ :=
    balancing_ordered_columns (fun i j => cols j i)
  refine ⟨z, marked, hz_mem, ?_, hcard, hsign, hconst⟩
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  simpa [mul_comm] using hAz i

/-- `Matrix.mulVec` form of Lemma I.1 (`A.mulVec z = 0`). -/
theorem balancing_ordered_matrix {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) :
    ∃ (z : Fin m → ℝ) (marked : Finset (Fin m)),
      (∀ j : Fin m, z j ∈ Set.Icc (-1 : ℝ) 1) ∧
      A.mulVec z = 0 ∧
      marked.card ≤ d ∧
      (∀ j : Fin m, j ∉ marked → z j = 1 ∨ z j = -1) ∧
      (∀ j₁ j₂ : Fin m, j₁ ≤ j₂ →
        (∀ j : Fin m, j₁ ≤ j → j ≤ j₂ → j ∉ marked) → z j₁ = z j₂) := by
  obtain ⟨z, marked, hz_mem, hAz, hcard, hsign, hconst⟩ := balancing_ordered_columns A
  refine ⟨z, marked, hz_mem, ?_, hcard, hsign, hconst⟩
  funext i
  exact hAz i

/-- Ordered-list form of Lemma I.1 (directly matching the concatenated leaf-difference list `A_0`
in Lemma A.6, lines 1337–1340). -/
theorem balancing_ordered_list {d : ℕ} (cols : List (Fin d → ℝ)) :
    ∃ (z : Fin cols.length → ℝ) (marked : Finset (Fin cols.length)),
      (∀ j : Fin cols.length, z j ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∑ j : Fin cols.length, z j • cols.get j) = 0 ∧
      marked.card ≤ d ∧
      (∀ j : Fin cols.length, j ∉ marked → z j = 1 ∨ z j = -1) ∧
      (∀ j₁ j₂ : Fin cols.length, j₁ ≤ j₂ →
        (∀ j : Fin cols.length, j₁ ≤ j → j ≤ j₂ → j ∉ marked) → z j₁ = z j₂) :=
  balancing_ordered_column_vecs cols.get

end LeanCubic.AppendixI
