import LeanCubic.Model
import LeanCubic.UpperBound.RWTree
import LeanCubic.AppendixI.HobbyRice
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Appendix A.4: Rounding Rates While Preserving Prescribed Integrals

This module formalizes Appendix A.4 (pp. 25–27, lines 1306–1388) of
*Optimal Query Complexity of Exact Envy-Free Cake Cutting*:

* **Lemma A.6 (`res:A.6`: Rounding on a private grid)** (`rounding_on_private_grid`):
  Given coarse intervals subdivided into ordered leaves, allowed color sets, initial coarse
  distributions, and per-leaf color vector contributions in `ℝ^d`, there exist leaf distributions
  and at most `2 * d` marked leaves preserving the exact total vector such that unmarked leaves
  are integral (`{0, 1}`-valued) and every consecutive unmarked run within a coarse interval has a
  single color.
* **Basic-feasible-solution rate sparsification** (`bfs_rate_sparsification`):
  Reduces nonnegative cell color rates summing to `1` while preserving `D` linear moments so that
  `∑_A (|supp_A| - 1) ≤ D` (hence at most `D` fractional cells and at most `2 * D` total active
  cell-color pairs on fractional cells).
* **Weighted-median bisection in `RWTree`** (`weighted_median_bisection`):
  Splits a chart cell `(a, b, rc)` using at most `|act|` cut queries (plus active child readings)
  so that both disjoint children have active reader mass at most `(3 / 4)` of the parent's,
  valid for *every* legal Robertson–Webb cut reply including zero-value plateaus.
* **Lemma A.5 (`res:A.5`: Preserving finitely many moments)**:
  - General bound (`preserving_finitely_many_moments_general`): assigns a recorded chart to
    disjoint `IsCakeBundle` pieces with moment error `≤ e` in all `D` moments using
    `O(k * D * (1 + ⌈log(2 * k * D / e)⌉₊))` queries, with all new boundaries publicly read.
  - Log-free bound (`preserving_finitely_many_moments_log_free`): when each color names at most
    `R ≤ k^(1 - c)` readers and `D, 1/e` are polynomial in `k`, achieves error `≤ e` in all `D`
    moments using `O(k * D)` queries and creating `O(D)` new public boundaries.
-/

namespace LeanCubic.UpperBound

open scoped BigOperators
open Set MeasureTheory Filter

/-! ## Part 1: Lemma A.6 — Rounding on a Private Grid -/

section PrivateGrid

/-- A leaf index `(a, l)` on a private grid with `M_c` coarse intervals and `L a` leaves in
coarse interval `a`. -/
abbrev GridLeaf (M_c : ℕ) (L : Fin M_c → ℕ) :=
  Σ a : Fin M_c, Fin (L a)

/-- A layout of leaf color distributions together with a set of marked leaves. -/
private structure GridLayout (M_c : ℕ) (L : Fin M_c → ℕ) (Color : Type*) where
  p : (a : Fin M_c) → Fin (L a) → Color → ℝ
  marked : Finset (GridLeaf M_c L)

/-- Validity invariants of a layout on a private grid:
valid probability distributions supported on `allowed a`, `{0, 1}` integrality at every unmarked
leaf, and constant color across every consecutive unmarked run within each coarse interval. -/
private def IsValidGridLayout {M_c : ℕ} {L : Fin M_c → ℕ} {Color : Type*}
    [DecidableEq Color] (allowed : Fin M_c → Finset Color)
    (P : GridLayout M_c L Color) : Prop :=
  (∀ a l c, 0 ≤ P.p a l c) ∧
  (∀ a l c, c ∉ allowed a → P.p a l c = 0) ∧
  (∀ a l, ∑ c ∈ allowed a, P.p a l c = 1) ∧
  (∀ a l, (⟨a, l⟩ : GridLeaf M_c L) ∉ P.marked →
    ∃ c₀ ∈ allowed a, ∀ c, P.p a l c = if c = c₀ then 1 else 0) ∧
  (∀ a (l₁ l₂ : Fin (L a)), l₁ ≤ l₂ →
    (∀ l : Fin (L a), l₁ ≤ l → l ≤ l₂ → (⟨a, l⟩ : GridLeaf M_c L) ∉ P.marked) →
    P.p a l₁ = P.p a l₂)

/-- Contribution vector of layout `P` on leaf `(a, l)`. -/
private def leafContrib {M_c d : ℕ} {L : Fin M_c → ℕ} {Color : Type*}
    (allowed : Fin M_c → Finset Color)
    (vec : (a : Fin M_c) → Fin (L a) → Color → (Fin d → ℝ))
    (P : GridLayout M_c L Color) (a : Fin M_c) (l : Fin (L a)) : Fin d → ℝ :=
  ∑ c ∈ allowed a, P.p a l c • vec a l c

/-- Total contribution vector of layout `P` summed over all coarse intervals and leaves. -/
private def layoutContrib {M_c d : ℕ} {L : Fin M_c → ℕ} {Color : Type*}
    (allowed : Fin M_c → Finset Color)
    (vec : (a : Fin M_c) → Fin (L a) → Color → (Fin d → ℝ))
    (P : GridLayout M_c L Color) : Fin d → ℝ :=
  ∑ a : Fin M_c, ∑ l : Fin (L a), leafContrib allowed vec P a l

/-- Concatenated column index `(pair, coarse, leaf)` for simultaneous Hobby–Rice balancing across
`K` layout pairs in Lemma A.6 (lines 1336–1340). -/
private structure ColIdx (K M_c : ℕ) (L : Fin M_c → ℕ) where
  pair : Fin K
  coarse : Fin M_c
  leaf : Fin (L coarse)
deriving DecidableEq

private def colIdxEquiv (K M_c : ℕ) (L : Fin M_c → ℕ) :
    ColIdx K M_c L ≃ Fin K × GridLeaf M_c L where
  toFun x := (x.pair, ⟨x.coarse, x.leaf⟩)
  invFun y := ⟨y.1, y.2.1, y.2.2⟩
  left_inv x := by cases x; rfl
  right_inv y := by rcases y with ⟨_, ⟨_, _⟩⟩; rfl

private instance instFintypeColIdx (K M_c : ℕ) (L : Fin M_c → ℕ) :
    Fintype (ColIdx K M_c L) :=
  Fintype.ofEquiv (Fin K × GridLeaf M_c L) (colIdxEquiv K M_c L).symm

/-- Mixed-radix encoding `ColIdx K M_c L → ℕ` ordering lexicographically by
`(pair, coarse, leaf)` so that leaves of a fixed `(pair, coarse)` form a contiguous interval. -/
private def colIdxCode {K M_c : ℕ} {L : Fin M_c → ℕ} (x : ColIdx K M_c L) : ℕ :=
  let BL := (∑ a : Fin M_c, L a) + 1
  let BM := M_c + 1
  (x.pair.val * BM + x.coarse.val) * BL + x.leaf.val

private lemma leaf_lt_BL {M_c : ℕ} {L : Fin M_c → ℕ} (a : Fin M_c) (l : Fin (L a)) :
    l.val < (∑ a' : Fin M_c, L a') + 1 := by
  have hle : L a ≤ ∑ a' : Fin M_c, L a' :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  omega

private lemma colIdxCode_injective {K M_c : ℕ} {L : Fin M_c → ℕ} :
    Function.Injective (@colIdxCode K M_c L) := by
  intro x y h
  dsimp [colIdxCode] at h
  set BL := (∑ a : Fin M_c, L a) + 1
  set BM := M_c + 1
  have hxL : x.leaf.val < BL := leaf_lt_BL x.coarse x.leaf
  have hyL : y.leaf.val < BL := leaf_lt_BL y.coarse y.leaf
  have hxM : x.coarse.val < BM := Nat.lt_succ_of_lt x.coarse.isLt
  have hyM : y.coarse.val < BM := Nat.lt_succ_of_lt y.coarse.isLt
  have hdiv1 : x.pair.val * BM + x.coarse.val = y.pair.val * BM + y.coarse.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (x.pair.val * BM + x.coarse.val + 1) * BL ≤
          (y.pair.val * BM + y.coarse.val) * BL := Nat.mul_le_mul_right BL hlt
      nlinarith
    · have : (y.pair.val * BM + y.coarse.val + 1) * BL ≤
          (x.pair.val * BM + x.coarse.val) * BL := Nat.mul_le_mul_right BL hgt
      nlinarith
  have hleaf_val : x.leaf.val = y.leaf.val := by nlinarith
  have hpair_val : x.pair.val = y.pair.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (x.pair.val + 1) * BM ≤ y.pair.val * BM := Nat.mul_le_mul_right BM hlt
      nlinarith
    · have : (y.pair.val + 1) * BM ≤ x.pair.val * BM := Nat.mul_le_mul_right BM hgt
      nlinarith
  have hcoarse_val : x.coarse.val = y.coarse.val := by nlinarith
  rcases x with ⟨px, cx, lx⟩
  rcases y with ⟨py, cy, ly⟩
  dsimp at hpair_val hcoarse_val hleaf_val
  have hp : px = py := Fin.ext hpair_val
  have hc : cx = cy := Fin.ext hcoarse_val
  subst hp hc
  exact congrArg (ColIdx.mk px cx) (Fin.ext hleaf_val)

private instance instLinearOrderColIdx (K M_c : ℕ) (L : Fin M_c → ℕ) :
    LinearOrder (ColIdx K M_c L) :=
  LinearOrder.lift' colIdxCode colIdxCode_injective

private lemma colIdx_le_same {K M_c : ℕ} {L : Fin M_c → ℕ}
    (k : Fin K) (a : Fin M_c) {l₁ l₂ : Fin (L a)} (h : l₁ ≤ l₂) :
    (⟨k, a, l₁⟩ : ColIdx K M_c L) ≤ ⟨k, a, l₂⟩ := by
  change colIdxCode ⟨k, a, l₁⟩ ≤ colIdxCode ⟨k, a, l₂⟩
  dsimp [colIdxCode]
  have : l₁.val ≤ l₂.val := Fin.le_def.mp h
  omega

private lemma colIdx_between_same {K M_c : ℕ} {L : Fin M_c → ℕ}
    (k : Fin K) (a : Fin M_c) {l₁ l₂ : Fin (L a)} {y : ColIdx K M_c L}
    (h1 : (⟨k, a, l₁⟩ : ColIdx K M_c L) ≤ y)
    (h2 : y ≤ (⟨k, a, l₂⟩ : ColIdx K M_c L)) :
    ∃ l : Fin (L a), l₁ ≤ l ∧ l ≤ l₂ ∧ y = ⟨k, a, l⟩ := by
  change colIdxCode ⟨k, a, l₁⟩ ≤ colIdxCode y at h1
  change colIdxCode y ≤ colIdxCode ⟨k, a, l₂⟩ at h2
  dsimp [colIdxCode] at h1 h2
  set BL := (∑ a' : Fin M_c, L a') + 1
  set BM := M_c + 1
  have hl1 : l₁.val < BL := leaf_lt_BL a l₁
  have hl2 : l₂.val < BL := leaf_lt_BL a l₂
  have hyL : y.leaf.val < BL := leaf_lt_BL y.coarse y.leaf
  have haM : a.val < BM := Nat.lt_succ_of_lt a.isLt
  have hyM : y.coarse.val < BM := Nat.lt_succ_of_lt y.coarse.isLt
  have hprefix_eq : k.val * BM + a.val = y.pair.val * BM + y.coarse.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k.val * BM + a.val + 1) * BL ≤ (y.pair.val * BM + y.coarse.val) * BL :=
        Nat.mul_le_mul_right BL hlt
      nlinarith
    · have : (y.pair.val * BM + y.coarse.val + 1) * BL ≤ (k.val * BM + a.val) * BL :=
        Nat.mul_le_mul_right BL hgt
      nlinarith
  have hk_val : k.val = y.pair.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k.val + 1) * BM ≤ y.pair.val * BM := Nat.mul_le_mul_right BM hlt
      nlinarith
    · have : (y.pair.val + 1) * BM ≤ k.val * BM := Nat.mul_le_mul_right BM hgt
      nlinarith
  have ha_val : a.val = y.coarse.val := by nlinarith
  rcases y with ⟨py, cy, ly⟩
  dsimp at hk_val ha_val h1 h2 hprefix_eq
  have hpy : py = k := Fin.ext hk_val.symm
  have hcy : cy = a := Fin.ext ha_val.symm
  subst hpy hcy
  refine ⟨ly, Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega), rfl⟩

/-- Order isomorphism between `Fin (Fintype.card (ColIdx K M_c L))` and `ColIdx K M_c L`. -/
private noncomputable def colIdxOrderIso (K M_c : ℕ) (L : Fin M_c → ℕ) :
    Fin (Fintype.card (ColIdx K M_c L)) ≃o ColIdx K M_c L :=
  let iso := (Finset.univ : Finset (ColIdx K M_c L)).orderIsoOfFin (by simp)
  { toFun := fun j => (iso j).1
    invFun := fun x => iso.symm ⟨x, Finset.mem_univ x⟩
    left_inv := fun j => by simp
    right_inv := fun x => by simp
    map_rel_iff' := iso.map_rel_iff' }

/-- Mix a pair of valid layouts `(A, B)` using balancing coefficients `z_pair a l ∈ [-1, 1]` and
exceptional leaves `exc_pair`. -/
private noncomputable def mixPairLayout {M_c : ℕ} {L : Fin M_c → ℕ} {Color : Type*}
    [DecidableEq Color]
    (A B : GridLayout M_c L Color)
    (z_pair : (a : Fin M_c) → Fin (L a) → ℝ)
    (exc_pair : Finset (GridLeaf M_c L)) : GridLayout M_c L Color :=
  letI := Classical.decPred (fun u : GridLeaf M_c L => z_pair u.1 u.2 = 1)
  letI := Classical.decPred (fun u : GridLeaf M_c L => z_pair u.1 u.2 = -1)
  { p := fun a l c =>
      ((1 + z_pair a l) / 2) * A.p a l c + ((1 - z_pair a l) / 2) * B.p a l c
    marked := exc_pair ∪
      (A.marked.filter (fun u => z_pair u.1 u.2 = 1)) ∪
      (B.marked.filter (fun u => z_pair u.1 u.2 = -1)) }

private lemma mixPairLayout_valid {M_c : ℕ} {L : Fin M_c → ℕ} {Color : Type*}
    [DecidableEq Color] {allowed : Fin M_c → Finset Color}
    {A B : GridLayout M_c L Color}
    (hA : IsValidGridLayout allowed A) (hB : IsValidGridLayout allowed B)
    {z_pair : (a : Fin M_c) → Fin (L a) → ℝ}
    {exc_pair : Finset (GridLeaf M_c L)}
    (hz_mem : ∀ a l, z_pair a l ∈ Set.Icc (-1 : ℝ) 1)
    (hz_sign : ∀ a l, (⟨a, l⟩ : GridLeaf M_c L) ∉ exc_pair →
      z_pair a l = 1 ∨ z_pair a l = -1)
    (hz_run : ∀ a (l₁ l₂ : Fin (L a)), l₁ ≤ l₂ →
      (∀ l : Fin (L a), l₁ ≤ l → l ≤ l₂ → (⟨a, l⟩ : GridLeaf M_c L) ∉ exc_pair) →
      z_pair a l₁ = z_pair a l₂) :
    IsValidGridLayout allowed (mixPairLayout A B z_pair exc_pair) := by
  rcases hA with ⟨hA_nn, hA_supp, hA_sum, hA_int, hA_run⟩
  rcases hB with ⟨hB_nn, hB_supp, hB_sum, hB_int, hB_run⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a l c
    dsimp [mixPairLayout]
    have hz := hz_mem a l
    have h1 : 0 ≤ (1 + z_pair a l) / 2 := by linarith [hz.1]
    have h2 : 0 ≤ (1 - z_pair a l) / 2 := by linarith [hz.2]
    exact add_nonneg (mul_nonneg h1 (hA_nn a l c)) (mul_nonneg h2 (hB_nn a l c))
  · intro a l c hc
    dsimp [mixPairLayout]
    rw [hA_supp a l c hc, hB_supp a l c hc]
    ring
  · intro a l
    dsimp [mixPairLayout]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hA_sum a l, hB_sum a l]
    ring
  · intro a l hunm
    have hnot_exc : (⟨a, l⟩ : GridLeaf M_c L) ∉ exc_pair := by
      intro hmem
      apply hunm
      dsimp [mixPairLayout]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hmem)
    rcases hz_sign a l hnot_exc with hz1 | hzn1
    · have hnot_A : (⟨a, l⟩ : GridLeaf M_c L) ∉ A.marked := by
        intro hmem
        apply hunm
        dsimp [mixPairLayout]
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        rw [Finset.mem_filter]
        exact ⟨hmem, hz1⟩
      obtain ⟨c₀, hc₀, hAc⟩ := hA_int a l hnot_A
      refine ⟨c₀, hc₀, fun c => ?_⟩
      dsimp [mixPairLayout]
      rw [hz1, hAc c]
      ring
    · have hnot_B : (⟨a, l⟩ : GridLeaf M_c L) ∉ B.marked := by
        intro hmem
        apply hunm
        dsimp [mixPairLayout]
        refine Finset.mem_union_right _ ?_
        rw [Finset.mem_filter]
        exact ⟨hmem, hzn1⟩
      obtain ⟨c₀, hc₀, hBc⟩ := hB_int a l hnot_B
      refine ⟨c₀, hc₀, fun c => ?_⟩
      dsimp [mixPairLayout]
      rw [hzn1, hBc c]
      ring
  · intro a l₁ l₂ hl₁₂ hunm
    have hno_exc : ∀ l : Fin (L a), l₁ ≤ l → l ≤ l₂ →
        (⟨a, l⟩ : GridLeaf M_c L) ∉ exc_pair := by
      intro l h1 h2 hmem
      apply hunm l h1 h2
      dsimp [mixPairLayout]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hmem)
    have hzeq : ∀ l : Fin (L a), l₁ ≤ l → l ≤ l₂ → z_pair a l = z_pair a l₁ := by
      intro l h1 h2
      exact (hz_run a l₁ l h1 (fun l' g1 g2 => hno_exc l' g1 (le_trans g2 h2))).symm
    rcases hz_sign a l₁ (hno_exc l₁ le_rfl hl₁₂) with hz1 | hzn1
    · have hno_A : ∀ l : Fin (L a), l₁ ≤ l → l ≤ l₂ →
          (⟨a, l⟩ : GridLeaf M_c L) ∉ A.marked := by
        intro l h1 h2 hmem
        apply hunm l h1 h2
        dsimp [mixPairLayout]
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        rw [Finset.mem_filter]
        exact ⟨hmem, (hzeq l h1 h2).trans hz1⟩
      have hAeq := hA_run a l₁ l₂ hl₁₂ hno_A
      have hz2 : z_pair a l₂ = 1 := (hzeq l₂ hl₁₂ le_rfl).trans hz1
      funext c
      dsimp [mixPairLayout]
      rw [hz1, hz2, congrFun hAeq c]
      ring
    · have hno_B : ∀ l : Fin (L a), l₁ ≤ l → l ≤ l₂ →
          (⟨a, l⟩ : GridLeaf M_c L) ∉ B.marked := by
        intro l h1 h2 hmem
        apply hunm l h1 h2
        dsimp [mixPairLayout]
        refine Finset.mem_union_right _ ?_
        rw [Finset.mem_filter]
        exact ⟨hmem, (hzeq l h1 h2).trans hzn1⟩
      have hBeq := hB_run a l₁ l₂ hl₁₂ hno_B
      have hz2 : z_pair a l₂ = -1 := (hzeq l₂ hl₁₂ le_rfl).trans hzn1
      funext c
      dsimp [mixPairLayout]
      rw [hzn1, hz2, congrFun hBeq c]
      ring

private lemma mixPairLayout_marked_card_sum_le {M_c : ℕ} {L : Fin M_c → ℕ} {Color : Type*}
    [DecidableEq Color]
    (A B : GridLayout M_c L Color)
    (z_pair : (a : Fin M_c) → Fin (L a) → ℝ)
    (exc_pair : Finset (GridLeaf M_c L))
    (hz_sign : ∀ a l, (⟨a, l⟩ : GridLeaf M_c L) ∉ exc_pair →
      z_pair a l = 1 ∨ z_pair a l = -1) :
    (mixPairLayout A B z_pair exc_pair).marked.card +
      (mixPairLayout A B (fun a l => -z_pair a l) exc_pair).marked.card ≤
      A.marked.card + B.marked.card + 2 * exc_pair.card := by
  classical
  let M₁ := (mixPairLayout A B z_pair exc_pair).marked
  let M₂ := (mixPairLayout A B (fun a l => -z_pair a l) exc_pair).marked
  have hpoint : ∀ u : GridLeaf M_c L,
      (if u ∈ M₁ then 1 else 0) + (if u ∈ M₂ then 1 else 0) ≤
        (if u ∈ A.marked then 1 else 0) + (if u ∈ B.marked then 1 else 0) +
          2 * (if u ∈ exc_pair then 1 else 0) := by
    rintro ⟨a, l⟩
    by_cases hexc : (⟨a, l⟩ : GridLeaf M_c L) ∈ exc_pair
    · simp only [hexc, ↓reduceIte]
      split_ifs <;> omega
    · have hne1 : (1 : ℝ) ≠ -1 := by norm_num
      have hne2 : (-1 : ℝ) ≠ 1 := by norm_num
      rcases hz_sign a l hexc with hz1 | hzn1
      · have h1 : ((⟨a, l⟩ : GridLeaf M_c L) ∈ M₁) ↔ ⟨a, l⟩ ∈ A.marked := by
          dsimp [M₁, mixPairLayout]
          simp [hexc, hz1, hne1]
        have h2 : ((⟨a, l⟩ : GridLeaf M_c L) ∈ M₂) ↔ ⟨a, l⟩ ∈ B.marked := by
          dsimp [M₂, mixPairLayout]
          simp [hexc, hz1, hne2]
        simp [hexc, h1, h2]
      · have h1 : ((⟨a, l⟩ : GridLeaf M_c L) ∈ M₁) ↔ ⟨a, l⟩ ∈ B.marked := by
          dsimp [M₁, mixPairLayout]
          simp [hexc, hzn1, hne2]
        have h2 : ((⟨a, l⟩ : GridLeaf M_c L) ∈ M₂) ↔ ⟨a, l⟩ ∈ A.marked := by
          dsimp [M₂, mixPairLayout]
          constructor
          · intro hm
            simp only [Finset.mem_union, Finset.mem_filter, hexc, hzn1, false_or] at hm
            rcases hm with ⟨hA, _⟩ | ⟨_, hEq⟩
            · exact hA
            · norm_num at hEq
          · intro hA
            refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            rw [Finset.mem_filter]
            exact ⟨hA, by rw [hzn1]; norm_num⟩
        simp [hexc, h1, h2]
        omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (GridLeaf M_c L)))
    (fun u _ => hpoint u)
  have hcard : ∀ S : Finset (GridLeaf M_c L),
      (∑ u : GridLeaf M_c L, if u ∈ S then (1 : ℕ) else 0) = S.card := by
    intro S
    simp
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcard] at hsum
  exact hsum

private lemma mixPairLayout_contrib {M_c d : ℕ} {L : Fin M_c → ℕ} {Color : Type*}
    [DecidableEq Color]
    (allowed : Fin M_c → Finset Color)
    (vec : (a : Fin M_c) → Fin (L a) → Color → (Fin d → ℝ))
    (A B : GridLayout M_c L Color)
    (z_pair : (a : Fin M_c) → Fin (L a) → ℝ)
    (exc_pair : Finset (GridLeaf M_c L)) :
    (2 : ℝ) • layoutContrib allowed vec (mixPairLayout A B z_pair exc_pair) =
      (layoutContrib allowed vec A + layoutContrib allowed vec B) +
      ∑ a : Fin M_c, ∑ l : Fin (L a),
        z_pair a l • (leafContrib allowed vec A a l - leafContrib allowed vec B a l) := by
  funext r
  simp only [layoutContrib, leafContrib, mixPairLayout, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- Simultaneous pool-halving step: given `K` pairs `(A k, B k)` of valid layouts whose total
mark count across all `2 * K` layouts is at most `2 * d`, produces `K` valid layouts `pool'`
with total mark count at most `2 * d` and twice whose total vector equals the old pool's total
vector (lines 1336–1352). -/
private lemma halve_layout_pairs {K M_c d : ℕ} {L : Fin M_c → ℕ} {Color : Type*}
    [DecidableEq Color]
    (allowed : Fin M_c → Finset Color)
    (vec : (a : Fin M_c) → Fin (L a) → Color → (Fin d → ℝ))
    (A B : Fin K → GridLayout M_c L Color)
    (hA : ∀ k, IsValidGridLayout allowed (A k))
    (hB : ∀ k, IsValidGridLayout allowed (B k))
    (hmarks : ∑ k : Fin K, ((A k).marked.card + (B k).marked.card) ≤ 2 * d) :
    ∃ pool' : Fin K → GridLayout M_c L Color,
      (∀ k, IsValidGridLayout allowed (pool' k)) ∧
      (∑ k : Fin K, (pool' k).marked.card) ≤ 2 * d ∧
      (2 : ℝ) • (∑ k : Fin K, layoutContrib allowed vec (pool' k)) =
        ∑ k : Fin K, (layoutContrib allowed vec (A k) + layoutContrib allowed vec (B k)) := by
  classical
  let e := colIdxOrderIso K M_c L
  let colDiff : ColIdx K M_c L → (Fin d → ℝ) := fun x =>
    leafContrib allowed vec (A x.pair) x.coarse x.leaf -
      leafContrib allowed vec (B x.pair) x.coarse x.leaf
  obtain ⟨z, exc, hz_mem, hz_bal, hexc_card, hz_sign, hz_run⟩ :=
    LeanCubic.AppendixI.balancing_ordered_column_vecs
      (fun j : Fin (Fintype.card (ColIdx K M_c L)) => colDiff (e j))
  let z_x : (k : Fin K) → (a : Fin M_c) → Fin (L a) → ℝ :=
    fun k a l => z (e.symm ⟨k, a, l⟩)
  let exc_k : Fin K → Finset (GridLeaf M_c L) :=
    fun k => Finset.univ.filter (fun u => e.symm ⟨k, u.1, u.2⟩ ∈ exc)
  have hexc_sum : (∑ k : Fin K, (exc_k k).card) = exc.card := by
    let emb : (Σ k : Fin K, GridLeaf M_c L) ↪ Fin (Fintype.card (ColIdx K M_c L)) :=
      ⟨fun x => e.symm ⟨x.1, x.2.1, x.2.2⟩, fun x y h => by
        have h' := e.symm.injective h
        rcases x with ⟨kx, ⟨ax, lx⟩⟩
        rcases y with ⟨ky, ⟨ay, ly⟩⟩
        cases h'
        rfl⟩
    have hmap : ((Finset.univ : Finset (Fin K)).sigma exc_k).map emb = exc := by
      ext j
      simp only [Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and, exc_k,
        Finset.mem_filter]
      constructor
      · rintro ⟨⟨k, ⟨a, l⟩⟩, hj, rfl⟩
        exact hj
      · intro hj
        let x := e j
        refine ⟨⟨x.pair, ⟨x.coarse, x.leaf⟩⟩, ?_, ?_⟩
        · change e.symm x ∈ exc
          simpa [x] using hj
        · change e.symm x = j
          simp [x]
    rw [← Finset.card_sigma, ← Finset.card_map emb, hmap]
  have hz_bal_sum :
      (∑ k : Fin K, ∑ a : Fin M_c, ∑ l : Fin (L a),
        z_x k a l • (leafContrib allowed vec (A k) a l - leafContrib allowed vec (B k) a l)) = 0 := by
    have h1 : (∑ j : Fin (Fintype.card (ColIdx K M_c L)), z j • colDiff (e j)) =
        ∑ x : ColIdx K M_c L, z (e.symm x) • colDiff x := by
      rw [← Equiv.sum_comp e.toEquiv (fun x => z (e.symm x) • colDiff x)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
    have h2 : (∑ x : ColIdx K M_c L, z (e.symm x) • colDiff x) =
        ∑ p : Fin K × GridLeaf M_c L,
          z (e.symm ((colIdxEquiv K M_c L).symm p)) • colDiff ((colIdxEquiv K M_c L).symm p) := by
      rw [← Equiv.sum_comp (colIdxEquiv K M_c L).symm]
    rw [h1, h2, Fintype.sum_prod_type] at hz_bal
    rw [← hz_bal]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_sigma]
    rfl
  have hz_mem_k : ∀ k a l, z_x k a l ∈ Set.Icc (-1 : ℝ) 1 :=
    fun k a l => hz_mem (e.symm ⟨k, a, l⟩)
  have hz_mem_neg_k : ∀ k a l, -z_x k a l ∈ Set.Icc (-1 : ℝ) 1 := by
    intro k a l
    have h := hz_mem_k k a l
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hz_sign_k : ∀ k a l, (⟨a, l⟩ : GridLeaf M_c L) ∉ exc_k k →
      z_x k a l = 1 ∨ z_x k a l = -1 := by
    intro k a l hnot
    have hnot' : e.symm ⟨k, a, l⟩ ∉ exc := by
      intro hmem
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    exact hz_sign _ hnot'
  have hz_sign_neg_k : ∀ k a l, (⟨a, l⟩ : GridLeaf M_c L) ∉ exc_k k →
      -z_x k a l = 1 ∨ -z_x k a l = -1 := by
    intro k a l hnot
    rcases hz_sign_k k a l hnot with h1 | hn1
    · right; linarith
    · left; linarith
  have hz_run_k : ∀ k a (l₁ l₂ : Fin (L a)), l₁ ≤ l₂ →
      (∀ l : Fin (L a), l₁ ≤ l → l ≤ l₂ → (⟨a, l⟩ : GridLeaf M_c L) ∉ exc_k k) →
      z_x k a l₁ = z_x k a l₂ := by
    intro k a l₁ l₂ hl₁₂ hunm
    refine hz_run (e.symm ⟨k, a, l₁⟩) (e.symm ⟨k, a, l₂⟩)
      (e.symm.monotone (colIdx_le_same k a hl₁₂)) ?_
    intro j hj1 hj2 hmem
    have hle1 : (⟨k, a, l₁⟩ : ColIdx K M_c L) ≤ e j := by
      simpa using e.monotone hj1
    have hle2 : e j ≤ (⟨k, a, l₂⟩ : ColIdx K M_c L) := by
      simpa using e.monotone hj2
    obtain ⟨l, hl1, hl2, hej⟩ := colIdx_between_same k a hle1 hle2
    apply hunm l hl1 hl2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have : e.symm ⟨k, a, l⟩ = j := by
      rw [← hej]; simp
    rwa [this]
  have hz_run_neg_k : ∀ k a (l₁ l₂ : Fin (L a)), l₁ ≤ l₂ →
      (∀ l : Fin (L a), l₁ ≤ l → l ≤ l₂ → (⟨a, l⟩ : GridLeaf M_c L) ∉ exc_k k) →
      -z_x k a l₁ = -z_x k a l₂ :=
    fun k a l₁ l₂ hl₁₂ hunm => congrArg Neg.neg (hz_run_k k a l₁ l₂ hl₁₂ hunm)
  let Out₁ : Fin K → GridLayout M_c L Color :=
    fun k => mixPairLayout (A k) (B k) (z_x k) (exc_k k)
  let Out₂ : Fin K → GridLayout M_c L Color :=
    fun k => mixPairLayout (A k) (B k) (fun a l => -z_x k a l) (exc_k k)
  have hOut₁_valid : ∀ k, IsValidGridLayout allowed (Out₁ k) :=
    fun k => mixPairLayout_valid (hA k) (hB k) (hz_mem_k k) (hz_sign_k k) (hz_run_k k)
  have hOut₂_valid : ∀ k, IsValidGridLayout allowed (Out₂ k) :=
    fun k => mixPairLayout_valid (hA k) (hB k) (hz_mem_neg_k k) (hz_sign_neg_k k) (hz_run_neg_k k)
  have hOut₁_vec :
      (2 : ℝ) • (∑ k : Fin K, layoutContrib allowed vec (Out₁ k)) =
        ∑ k : Fin K, (layoutContrib allowed vec (A k) + layoutContrib allowed vec (B k)) := by
    dsimp only [Out₁]
    rw [Finset.smul_sum]
    simp_rw [mixPairLayout_contrib]
    rw [Finset.sum_add_distrib, hz_bal_sum, add_zero]
  have hOut₂_vec :
      (2 : ℝ) • (∑ k : Fin K, layoutContrib allowed vec (Out₂ k)) =
        ∑ k : Fin K, (layoutContrib allowed vec (A k) + layoutContrib allowed vec (B k)) := by
    dsimp only [Out₂]
    rw [Finset.smul_sum]
    simp_rw [mixPairLayout_contrib]
    rw [Finset.sum_add_distrib]
    have hneg : (∑ k : Fin K, ∑ a : Fin M_c, ∑ l : Fin (L a),
        (-z_x k a l) • (leafContrib allowed vec (A k) a l - leafContrib allowed vec (B k) a l)) =
        -(∑ k : Fin K, ∑ a : Fin M_c, ∑ l : Fin (L a),
          z_x k a l • (leafContrib allowed vec (A k) a l - leafContrib allowed vec (B k) a l)) := by
      simp_rw [neg_smul, Finset.sum_neg_distrib]
    rw [hneg, hz_bal_sum, neg_zero, add_zero]
  have hmarks_tot :
      (∑ k : Fin K, (Out₁ k).marked.card) + (∑ k : Fin K, (Out₂ k).marked.card) ≤ 4 * d := by
    have hle : (∑ k : Fin K, ((Out₁ k).marked.card + (Out₂ k).marked.card)) ≤
        ∑ k : Fin K, ((A k).marked.card + (B k).marked.card + 2 * (exc_k k).card) :=
      Finset.sum_le_sum fun k _ =>
        mixPairLayout_marked_card_sum_le (A k) (B k) (z_x k) (exc_k k) (hz_sign_k k)
    rw [Finset.sum_add_distrib] at hle
    have hrhs : (∑ k : Fin K, ((A k).marked.card + (B k).marked.card + 2 * (exc_k k).card)) =
        (∑ k : Fin K, ((A k).marked.card + (B k).marked.card)) +
          2 * (∑ k : Fin K, (exc_k k).card) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hrhs, hexc_sum] at hle
    omega
  by_cases hchoose : (∑ k : Fin K, (Out₁ k).marked.card) ≤ 2 * d
  · exact ⟨Out₁, hOut₁_valid, hchoose, hOut₁_vec⟩
  · have hchoose2 : (∑ k : Fin K, (Out₂ k).marked.card) ≤ 2 * d := by omega
    exact ⟨Out₂, hOut₂_valid, hchoose2, hOut₂_vec⟩

/-- Inductive halving of a pool of `2^r` valid layouts with at most `2 * d` marks in total down
to a single valid layout with at most `2 * d` marks and the pool's average total vector. -/
private lemma halve_pool_to_singleton {M_c d : ℕ} {L : Fin M_c → ℕ} {Color : Type*}
    [DecidableEq Color]
    (allowed : Fin M_c → Finset Color)
    (vec : (a : Fin M_c) → Fin (L a) → Color → (Fin d → ℝ)) :
    ∀ (r : ℕ) (pool : Fin (2 ^ r) → GridLayout M_c L Color),
      (∀ t, IsValidGridLayout allowed (pool t)) →
      (∑ t : Fin (2 ^ r), (pool t).marked.card) ≤ 2 * d →
      ∃ P : GridLayout M_c L Color,
        IsValidGridLayout allowed P ∧
        P.marked.card ≤ 2 * d ∧
        ((2 : ℝ) ^ r) • layoutContrib allowed vec P =
          ∑ t : Fin (2 ^ r), layoutContrib allowed vec (pool t)
  | 0, pool, hvalid, hmarks => by
      refine ⟨pool 0, hvalid 0, ?_, ?_⟩
      · simpa using hmarks
      · simp
  | r + 1, pool, hvalid, hmarks => by
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
      let poolCast : Fin (2 ^ r + 2 ^ r) → GridLayout M_c L Color :=
        fun t => pool (t.cast hpow.symm)
      let A : Fin (2 ^ r) → GridLayout M_c L Color :=
        fun k => poolCast (Fin.castAdd (2 ^ r) k)
      let B : Fin (2 ^ r) → GridLayout M_c L Color :=
        fun k => poolCast (Fin.natAdd (2 ^ r) k)
      have hsum_marks :
          ∑ k : Fin (2 ^ r), ((A k).marked.card + (B k).marked.card) ≤ 2 * d := by
        rw [Finset.sum_add_distrib]
        have h1 : (∑ k : Fin (2 ^ r), (A k).marked.card) +
            (∑ k : Fin (2 ^ r), (B k).marked.card) =
            ∑ t : Fin (2 ^ r + 2 ^ r), (poolCast t).marked.card := by
          rw [Fin.sum_univ_add]
        have h2 : (∑ t : Fin (2 ^ r + 2 ^ r), (poolCast t).marked.card) =
            ∑ t : Fin (2 ^ (r + 1)), (pool t).marked.card :=
          Finset.sum_bij (fun t _ => t.cast hpow.symm)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun u _ => ⟨u.cast hpow, Finset.mem_univ _, by ext; rfl⟩)
            (fun _ _ => rfl)
        omega
      obtain ⟨pool', hvalid', hmarks', hvec'⟩ :=
        halve_layout_pairs allowed vec A B
          (fun k => hvalid _) (fun k => hvalid _) hsum_marks
      obtain ⟨P, hP_valid, hP_marks, hP_vec⟩ :=
        halve_pool_to_singleton allowed vec r pool' hvalid' hmarks'
      refine ⟨P, hP_valid, hP_marks, ?_⟩
      have hsplit_vec :
          ∑ k : Fin (2 ^ r), (layoutContrib allowed vec (A k) + layoutContrib allowed vec (B k)) =
            ∑ t : Fin (2 ^ (r + 1)), layoutContrib allowed vec (pool t) := by
        rw [Finset.sum_add_distrib]
        have h1 : (∑ k : Fin (2 ^ r), layoutContrib allowed vec (A k)) +
            (∑ k : Fin (2 ^ r), layoutContrib allowed vec (B k)) =
            ∑ t : Fin (2 ^ r + 2 ^ r), layoutContrib allowed vec (poolCast t) := by
          rw [Fin.sum_univ_add]
        rw [h1]
        exact Finset.sum_bij (fun t _ => t.cast hpow.symm)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun u _ => ⟨u.cast hpow, Finset.mem_univ _, by ext; rfl⟩)
          (fun _ _ => rfl)
      calc ((2 : ℝ) ^ (r + 1)) • layoutContrib allowed vec P
          = (2 : ℝ) • (((2 : ℝ) ^ r) • layoutContrib allowed vec P) := by
              rw [pow_succ, mul_comm, mul_smul]
        _ = (2 : ℝ) • (∑ k : Fin (2 ^ r), layoutContrib allowed vec (pool' k)) := by
              rw [hP_vec]
        _ = ∑ t : Fin (2 ^ (r + 1)), layoutContrib allowed vec (pool t) := by
              rw [hvec', hsplit_vec]

/-- Expand an integer multiplicity table `m : Color → ℕ` summing to `N` over `S : Finset Color`
into an explicit lookup `Fin N → Color` taking each color `c ∈ S` with multiplicity `m c`. -/
private lemma exists_color_expansion {Color : Type*} [DecidableEq Color]
    (S : Finset Color) (m : Color → ℕ) {N d : ℕ} (hsum : ∑ c ∈ S, m c = N) :
    ∃ pick : Fin N → Color,
      (∀ t : Fin N, pick t ∈ S) ∧
      ∀ f : Color → (Fin d → ℝ),
        (∑ t : Fin N, f (pick t)) = ∑ c ∈ S, (m c : ℝ) • f c := by
  suffices ∀ (T : Finset Color),
      ∃ pick : Fin (∑ c ∈ T, m c) → Color,
        (∀ t, pick t ∈ T) ∧
        ∀ f : Color → (Fin d → ℝ),
          (∑ t : Fin (∑ c ∈ T, m c), f (pick t)) = ∑ c ∈ T, (m c : ℝ) • f c by
    obtain ⟨pick, hmem, hval⟩ := this S
    subst hsum
    exact ⟨pick, hmem, hval⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
      refine ⟨fun t => Fin.elim0 (t.cast Finset.sum_empty),
        fun t => Fin.elim0 (t.cast Finset.sum_empty), fun f => ?_⟩
      exact (Finset.sum_eq_zero (fun t _ => Fin.elim0 (t.cast Finset.sum_empty))).trans
        Finset.sum_empty.symm
  | insert c₀ T hc₀ ih =>
      obtain ⟨pickT, hmemT, hvalT⟩ := ih
      have hcard : ∑ c ∈ insert c₀ T, m c = m c₀ + ∑ c ∈ T, m c := Finset.sum_insert hc₀
      let pickBoth : Fin (m c₀ + ∑ c ∈ T, m c) → Color :=
        Fin.addCases (fun _ => c₀) pickT
      refine ⟨fun t => pickBoth (t.cast hcard), ?_, ?_⟩
      · intro t
        let t' := t.cast hcard
        change pickBoth t' ∈ insert c₀ T
        refine Fin.addCases (m := m c₀) (n := ∑ c ∈ T, m c)
          (motive := fun u => pickBoth u ∈ insert c₀ T)
          (fun x => by
            change Fin.addCases (fun _ => c₀) pickT (Fin.castAdd _ x) ∈ insert c₀ T
            rw [Fin.addCases_left]
            exact Finset.mem_insert_self c₀ T)
          (fun u => by
            change Fin.addCases (fun _ => c₀) pickT (Fin.natAdd _ u) ∈ insert c₀ T
            rw [Fin.addCases_right]
            exact Finset.mem_insert_of_mem (hmemT u)) t'
      · intro f
        have hbij : (∑ t : Fin (∑ c ∈ insert c₀ T, m c), f (pickBoth (t.cast hcard))) =
            ∑ u : Fin (m c₀ + ∑ c ∈ T, m c), f (pickBoth u) :=
          Finset.sum_bij (fun t _ => t.cast hcard)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun u _ => ⟨u.cast hcard.symm, Finset.mem_univ _, by ext; rfl⟩)
            (fun _ _ => rfl)
        rw [hbij, Fin.sum_univ_add, Finset.sum_insert hc₀]
        congr 1
        · simp only [pickBoth, Fin.addCases_left, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin]
          rw [Nat.cast_smul_eq_nsmul]
        · simpa only [pickBoth, Fin.addCases_right] using hvalT f

/-- Dyadic denominator `2^s` case of Lemma A.6 (lines 1334–1352). -/
private lemma rounding_on_private_grid_dyadic {M_c d : ℕ} {L : Fin M_c → ℕ} {Color : Type*}
    [DecidableEq Color]
    (allowed : Fin M_c → Finset Color)
    (vec : (a : Fin M_c) → Fin (L a) → Color → (Fin d → ℝ))
    (s : ℕ) (m : Fin M_c → Color → ℕ)
    (hm_sum : ∀ a : Fin M_c, ∑ c ∈ allowed a, m a c = 2 ^ s) :
    ∃ P : GridLayout M_c L Color,
      IsValidGridLayout allowed P ∧
      P.marked.card ≤ 2 * d ∧
      layoutContrib allowed vec P =
        ∑ a : Fin M_c, ∑ l : Fin (L a), ∑ c ∈ allowed a,
          ((m a c : ℝ) / ((2 : ℝ) ^ s)) • vec a l c := by
  have hexp : ∀ a : Fin M_c,
      ∃ pick : Fin (2 ^ s) → Color,
        (∀ t, pick t ∈ allowed a) ∧
        ∀ f : Color → (Fin d → ℝ),
          (∑ t : Fin (2 ^ s), f (pick t)) = ∑ c ∈ allowed a, (m a c : ℝ) • f c :=
    fun a => exists_color_expansion (allowed a) (m a) (hm_sum a)
  choose pick hpick_mem hpick_sum using hexp
  let pool : Fin (2 ^ s) → GridLayout M_c L Color := fun t =>
    { p := fun a _ c => if c = pick a t then 1 else 0
      marked := ∅ }
  have hpool_valid : ∀ t : Fin (2 ^ s), IsValidGridLayout allowed (pool t) := by
    intro t
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a l c; dsimp [pool]; split_ifs <;> norm_num
    · intro a l c hc
      dsimp [pool]
      have hne : c ≠ pick a t := fun h => hc (h ▸ hpick_mem a t)
      simp [hne]
    · intro a l
      dsimp [pool]
      simp [hpick_mem a t]
    · intro a l _
      exact ⟨pick a t, hpick_mem a t, fun _ => rfl⟩
    · intro a l₁ l₂ _ _; rfl
  obtain ⟨P, hP_valid, hP_marks, hP_vec⟩ :=
    halve_pool_to_singleton allowed vec s pool hpool_valid (by simp [pool])
  refine ⟨P, hP_valid, hP_marks, ?_⟩
  have hpool_tot :
      (∑ t : Fin (2 ^ s), layoutContrib allowed vec (pool t)) =
        ((2 : ℝ) ^ s) • ∑ a : Fin M_c, ∑ l : Fin (L a), ∑ c ∈ allowed a,
          ((m a c : ℝ) / ((2 : ℝ) ^ s)) • vec a l c := by
    simp only [layoutContrib, leafContrib, pool]
    rw [Finset.sum_comm]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hinner : ∀ t : Fin (2 ^ s),
        (∑ c ∈ allowed a, (if c = pick a t then (1 : ℝ) else 0) • vec a l c) =
          vec a l (pick a t) := by
      intro t
      rw [Finset.sum_eq_single (pick a t)]
      · simp
      · intro c _ hc; simp [hc]
      · intro hnot; exact False.elim (hnot (hpick_mem a t))
    simp_rw [hinner, hpick_sum a (vec a l), Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h2s_ne : ((2 : ℝ) ^ s) ≠ 0 := pow_ne_zero s (by norm_num)
    rw [smul_smul, mul_div_cancel₀ _ h2s_ne]
  have h2s_ne : ((2 : ℝ) ^ s) ≠ 0 := pow_ne_zero s (by norm_num)
  rw [hpool_tot] at hP_vec
  exact (smul_right_injective (Fin d → ℝ) h2s_ne) hP_vec

/-- Dyadic approximation of a probability distribution `p₀` on `S : Finset Color` with denominator
`2^s` and `ℓ^∞` coordinate error at most `|S| / 2^s`. -/
private lemma dyadic_approx_dist {Color : Type*} [DecidableEq Color]
    {S : Finset Color} (hS : S.Nonempty)
    {p₀ : Color → ℝ} (hnn : ∀ c, 0 ≤ p₀ c) (hsupp : ∀ c, c ∉ S → p₀ c = 0)
    (hsum : ∑ c ∈ S, p₀ c = 1) (s : ℕ) :
    ∃ m : Color → ℕ,
      (∀ c, c ∉ S → m c = 0) ∧
      (∑ c ∈ S, m c = 2 ^ s) ∧
      (∀ c, |(m c : ℝ) / ((2 : ℝ) ^ s) - p₀ c| ≤ (S.card : ℝ) / ((2 : ℝ) ^ s)) := by
  obtain ⟨c_star, hc_star⟩ := hS
  let T := S.erase c_star
  let q : Color → ℕ := fun c => ⌊p₀ c * ((2 : ℝ) ^ s)⌋₊
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := pow_pos (by norm_num) s
  have hq_le : ∀ c, (q c : ℝ) ≤ p₀ c * ((2 : ℝ) ^ s) :=
    fun c => Nat.floor_le (mul_nonneg (hnn c) h2s_pos.le)
  have hq_gt : ∀ c, p₀ c * ((2 : ℝ) ^ s) < (q c : ℝ) + 1 :=
    fun c => Nat.lt_floor_add_one _
  have hsum_q_le : ∑ c ∈ T, q c ≤ 2 ^ s := by
    have hreal : ((∑ c ∈ T, q c : ℕ) : ℝ) ≤ (((2 ^ s : ℕ) : ℝ)) := by
      push_cast
      calc ∑ c ∈ T, (q c : ℝ)
          ≤ ∑ c ∈ T, p₀ c * ((2 : ℝ) ^ s) := Finset.sum_le_sum fun c _ => hq_le c
        _ ≤ ∑ c ∈ S, p₀ c * ((2 : ℝ) ^ s) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset c_star S)
              (fun c _ _ => mul_nonneg (hnn c) h2s_pos.le)
        _ = (∑ c ∈ S, p₀ c) * ((2 : ℝ) ^ s) := by rw [← Finset.sum_mul]
        _ = (2 : ℝ) ^ s := by rw [hsum, one_mul]
    exact Nat.cast_le.mp hreal
  let m : Color → ℕ := fun c =>
    if c = c_star then 2 ^ s - ∑ c' ∈ T, q c'
    else if c ∈ S then q c
    else 0
  have hm_out : ∀ c, c ∉ S → m c = 0 := by
    intro c hc
    have hne : c ≠ c_star := fun h => hc (h ▸ hc_star)
    simp [m, hne, hc]
  have hm_T : ∀ c ∈ T, m c = q c := by
    intro c hc
    rcases Finset.mem_erase.mp hc with ⟨hne, hmem⟩
    simp [m, hne, hmem]
  have hm_sum : ∑ c ∈ S, m c = 2 ^ s := by
    rw [← Finset.add_sum_erase S m hc_star]
    have h1 : m c_star = 2 ^ s - ∑ c' ∈ T, q c' := by simp [m]
    have h2 : ∑ c ∈ T, m c = ∑ c ∈ T, q c := Finset.sum_congr rfl hm_T
    change m c_star + ∑ c ∈ T, m c = 2 ^ s
    rw [h1, h2]
    omega
  have hfloor_err : ∀ c', |(q c' : ℝ) / ((2 : ℝ) ^ s) - p₀ c'| ≤ (1 : ℝ) / ((2 : ℝ) ^ s) := by
    intro c'
    have h1 := hq_le c'
    have h2 := hq_gt c'
    have heq : (q c' : ℝ) / ((2 : ℝ) ^ s) - p₀ c' =
        ((q c' : ℝ) - p₀ c' * ((2 : ℝ) ^ s)) / ((2 : ℝ) ^ s) := by
      rw [sub_div, mul_div_cancel_right₀ _ h2s_pos.ne']
    rw [heq, abs_div, abs_of_pos h2s_pos]
    refine div_le_div_of_nonneg_right ?_ h2s_pos.le
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  refine ⟨m, hm_out, hm_sum, fun c => ?_⟩
  by_cases hcS : c ∈ S
  · by_cases hcc : c = c_star
    · have hdiff_sum :
          ((m c : ℝ) / ((2 : ℝ) ^ s) - p₀ c) =
            - ∑ c' ∈ T, ((m c' : ℝ) / ((2 : ℝ) ^ s) - p₀ c') := by
        subst hcc
        have htot : ∑ c' ∈ S, ((m c' : ℝ) / ((2 : ℝ) ^ s) - p₀ c') = 0 := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum]
          have hm_cast : (∑ c' ∈ S, (m c' : ℝ)) = (2 : ℝ) ^ s := by
            exact_mod_cast hm_sum
          rw [hm_cast, div_self h2s_pos.ne', sub_self]
        rw [← Finset.add_sum_erase S _ hc_star] at htot
        change ((m c : ℝ) / ((2 : ℝ) ^ s) - p₀ c) +
          ∑ c' ∈ T, ((m c' : ℝ) / ((2 : ℝ) ^ s) - p₀ c') = 0 at htot
        linarith
      rw [hdiff_sum, abs_neg]
      calc |∑ c' ∈ T, ((m c' : ℝ) / ((2 : ℝ) ^ s) - p₀ c')|
          ≤ ∑ c' ∈ T, |(m c' : ℝ) / ((2 : ℝ) ^ s) - p₀ c'| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c' ∈ T, (1 : ℝ) / ((2 : ℝ) ^ s) := by
            refine Finset.sum_le_sum fun c' hc' => ?_
            rw [hm_T c' hc']
            exact hfloor_err c'
        _ = (T.card : ℝ) / ((2 : ℝ) ^ s) := by
            simp [div_eq_mul_inv]
        _ ≤ (S.card : ℝ) / ((2 : ℝ) ^ s) := by
            refine div_le_div_of_nonneg_right ?_ h2s_pos.le
            exact Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset c_star S))
    · have hcT : c ∈ T := Finset.mem_erase.mpr ⟨hcc, hcS⟩
      rw [hm_T c hcT]
      have hcard_pos : (1 : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast Finset.Nonempty.card_pos ⟨c_star, hc_star⟩
      exact le_trans (hfloor_err c) (div_le_div_of_nonneg_right hcard_pos h2s_pos.le)
  · rw [hm_out c hcS, hsupp c hcS]
    simp only [Nat.cast_zero, zero_div, sub_zero, abs_zero]
    exact div_nonneg (Nat.cast_nonneg _) h2s_pos.le

private lemma continuous_sum_finset {X α E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset α) {f : α → X → E} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x => ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_sum_finset {α ι E : Type*} {l : Filter ι}
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset α) {f : α → ι → E} {g : α → E}
    (hf : ∀ a ∈ s, Tendsto (f a) l (nhds (g a))) :
    Tendsto (fun n => ∑ a ∈ s, f a n) l (nhds (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- **Lemma A.6 (`res:A.6`: Rounding on a private grid)** (Appendix A.4, p. 25, lines 1325–1358):
Each of `M_c` coarse intervals `a` has a probability distribution `p₀ a` supported on a nonempty
allowed color set `allowed a` and is subdivided into `L a` ordered leaves, where color `c` on leaf
`(a, l)` contributes `vec a l c : Fin d → ℝ`. There exist leaf distributions `p` and a marked leaf
set `marked` of size at most `2 * d` with the exact same total vector such that unmarked leaves
are `{0, 1}`-integral and every consecutive run of unmarked leaves within a coarse interval has a
single color. -/
theorem rounding_on_private_grid {M_c d : ℕ} {L : Fin M_c → ℕ} {Color : Type*}
    [Fintype Color] [DecidableEq Color]
    (allowed : Fin M_c → Finset Color)
    (h_nonempty : ∀ a : Fin M_c, (allowed a).Nonempty)
    (p₀ : Fin M_c → Color → ℝ)
    (hp₀_nonneg : ∀ a c, 0 ≤ p₀ a c)
    (hp₀_supp : ∀ a c, c ∉ allowed a → p₀ a c = 0)
    (hp₀_sum : ∀ a, ∑ c ∈ allowed a, p₀ a c = 1)
    (vec : (a : Fin M_c) → Fin (L a) → Color → (Fin d → ℝ)) :
    ∃ (p : (a : Fin M_c) → Fin (L a) → Color → ℝ)
      (marked : Finset (GridLeaf M_c L)),
      (∀ a l c, 0 ≤ p a l c) ∧
      (∀ a l c, c ∉ allowed a → p a l c = 0) ∧
      (∀ a l, ∑ c ∈ allowed a, p a l c = 1) ∧
      (∑ a : Fin M_c, ∑ l : Fin (L a), ∑ c ∈ allowed a, p a l c • vec a l c =
        ∑ a : Fin M_c, ∑ l : Fin (L a), ∑ c ∈ allowed a, p₀ a c • vec a l c) ∧
      marked.card ≤ 2 * d ∧
      (∀ (a : Fin M_c) (l : Fin (L a)), (⟨a, l⟩ : GridLeaf M_c L) ∉ marked →
        ∃ c₀ ∈ allowed a, p a l c₀ = 1 ∧ ∀ c, c ≠ c₀ → p a l c = 0) ∧
      (∀ (a : Fin M_c) (l₁ l₂ : Fin (L a)), l₁ ≤ l₂ →
        (∀ l : Fin (L a), l₁ ≤ l → l ≤ l₂ → (⟨a, l⟩ : GridLeaf M_c L) ∉ marked) →
        p a l₁ = p a l₂) := by
  rcases Nat.eq_zero_or_pos M_c with rfl | hM_pos
  · refine ⟨fun a => Fin.elim0 a, ∅, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
      fun a => Fin.elim0 a, by simp, Nat.zero_le _, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  -- Discrete configuration space: `(marked, unmColor)`
  let Cfg := Finset (GridLeaf M_c L) × ((a : Fin M_c) → Fin (L a) → Color)
  let ValidCfg : Cfg → Prop := fun cfg =>
    cfg.1.card ≤ 2 * d ∧
    (∀ a l, (⟨a, l⟩ : GridLeaf M_c L) ∉ cfg.1 → cfg.2 a l ∈ allowed a) ∧
    (∀ a (l₁ l₂ : Fin (L a)), l₁ ≤ l₂ →
      (∀ l : Fin (L a), l₁ ≤ l → l ≤ l₂ → (⟨a, l⟩ : GridLeaf M_c L) ∉ cfg.1) →
      cfg.2 a l₁ = cfg.2 a l₂)
  let validCfgs : Finset Cfg :=
    @Finset.filter Cfg ValidCfg (Classical.decPred ValidCfg) Finset.univ
  let ProbSpace := (a : Fin M_c) → Fin (L a) → Color → ℝ
  let Cube : Set ProbSpace :=
    Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)))
  have hCube_compact : IsCompact Cube :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  let Feasible : Cfg → Set ProbSpace := fun cfg =>
    { p | (∀ a l c, p a l c ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ a l c, c ∉ allowed a → p a l c = 0) ∧
          (∀ a l, ∑ c ∈ allowed a, p a l c = 1) ∧
          (∀ a l, (⟨a, l⟩ : GridLeaf M_c L) ∉ cfg.1 →
            ∀ c, p a l c = if c = cfg.2 a l then 1 else 0) }
  have hcoord_cont : ∀ (a : Fin M_c) (l : Fin (L a)) (c : Color),
      Continuous (fun p : ProbSpace => p a l c) :=
    fun a l c => (continuous_apply c).comp ((continuous_apply l).comp (continuous_apply a))
  have hFeasible_compact : ∀ cfg : Cfg, IsCompact (Feasible cfg) := by
    intro cfg
    have hsub : Feasible cfg ⊆ Cube := by
      intro p hp a _ l _ c _
      exact hp.1 a l c
    have hclosed1 : IsClosed { p : ProbSpace | ∀ a l c, p a l c ∈ Set.Icc (0 : ℝ) 1 } := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun a => isClosed_iInter fun l => isClosed_iInter fun c =>
        isClosed_Icc.preimage (hcoord_cont a l c)
    have hclosed2 : IsClosed { p : ProbSpace | ∀ a l c, c ∉ allowed a → p a l c = 0 } := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun a => isClosed_iInter fun l => isClosed_iInter fun c =>
        isClosed_iInter fun _ => isClosed_eq (hcoord_cont a l c) continuous_const
    have hclosed3 : IsClosed { p : ProbSpace | ∀ a l, ∑ c ∈ allowed a, p a l c = 1 } := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun a => isClosed_iInter fun l =>
        isClosed_eq (continuous_sum_finset _ fun c _ => hcoord_cont a l c) continuous_const
    have hclosed4 : IsClosed { p : ProbSpace | ∀ a l, (⟨a, l⟩ : GridLeaf M_c L) ∉ cfg.1 →
        ∀ c, p a l c = if c = cfg.2 a l then 1 else 0 } := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun a => isClosed_iInter fun l => isClosed_iInter fun _ =>
        isClosed_iInter fun c => isClosed_eq (hcoord_cont a l c) continuous_const
    have hFeas_eq : Feasible cfg =
        { p : ProbSpace | ∀ a l c, p a l c ∈ Set.Icc (0 : ℝ) 1 } ∩
        ({ p : ProbSpace | ∀ a l c, c ∉ allowed a → p a l c = 0 } ∩
         ({ p : ProbSpace | ∀ a l, ∑ c ∈ allowed a, p a l c = 1 } ∩
          { p : ProbSpace | ∀ a l, (⟨a, l⟩ : GridLeaf M_c L) ∉ cfg.1 →
            ∀ c, p a l c = if c = cfg.2 a l then 1 else 0 })) := rfl
    rw [hFeas_eq]
    exact IsCompact.of_isClosed_subset hCube_compact
      (hclosed1.inter (hclosed2.inter (hclosed3.inter hclosed4))) hsub
  let totalMap : ProbSpace → (Fin d → ℝ) := fun p =>
    ∑ a : Fin M_c, ∑ l : Fin (L a), ∑ c ∈ allowed a, p a l c • vec a l c
  have htotal_cont : Continuous totalMap :=
    continuous_sum_finset _ fun a _ =>
      continuous_sum_finset _ fun l _ =>
        continuous_sum_finset _ fun c _ =>
          (hcoord_cont a l c).smul continuous_const
  let BigImage : Set (Fin d → ℝ) := ⋃ cfg ∈ validCfgs, totalMap '' (Feasible cfg)
  have hBig_closed : IsClosed BigImage :=
    (validCfgs.isCompact_biUnion fun cfg _ => (hFeasible_compact cfg).image htotal_cont).isClosed
  -- Dyadic sequence `s ↦ v_s ∈ BigImage` converging to the real target vector
  have hdyadic : ∀ s : ℕ, ∃ m : Fin M_c → Color → ℕ,
      (∀ a, ∑ c ∈ allowed a, m a c = 2 ^ s) ∧
      (∀ a c, |(m a c : ℝ) / ((2 : ℝ) ^ s) - p₀ a c| ≤
        ((allowed a).card : ℝ) / ((2 : ℝ) ^ s)) := by
    intro s
    have h_each : ∀ a : Fin M_c, ∃ ma : Color → ℕ,
        (∑ c ∈ allowed a, ma c = 2 ^ s) ∧
        (∀ c, |(ma c : ℝ) / ((2 : ℝ) ^ s) - p₀ a c| ≤ ((allowed a).card : ℝ) / ((2 : ℝ) ^ s)) := by
      intro a
      obtain ⟨ma, _, h2, h3⟩ := dyadic_approx_dist (h_nonempty a) (hp₀_nonneg a)
        (hp₀_supp a) (hp₀_sum a) s
      exact ⟨ma, h2, h3⟩
    choose m hm_sum hm_err using h_each
    exact ⟨m, hm_sum, hm_err⟩
  choose mSeq hmSeq_sum hmSeq_err using hdyadic
  let vSeq : ℕ → (Fin d → ℝ) := fun s =>
    ∑ a : Fin M_c, ∑ l : Fin (L a), ∑ c ∈ allowed a,
      ((mSeq s a c : ℝ) / ((2 : ℝ) ^ s)) • vec a l c
  let vTarget : Fin d → ℝ :=
    ∑ a : Fin M_c, ∑ l : Fin (L a), ∑ c ∈ allowed a, p₀ a c • vec a l c
  have hvSeq_mem : ∀ s : ℕ, vSeq s ∈ BigImage := by
    intro s
    obtain ⟨P, hP_valid, hP_marks, hP_vec⟩ :=
      rounding_on_private_grid_dyadic allowed vec s (mSeq s) (hmSeq_sum s)
    rcases hP_valid with ⟨hP_nn, hP_supp, hP_sum, hP_int, hP_run⟩
    have h_ne_ex : ∀ a : Fin M_c, ∃ c, c ∈ allowed a := fun a => h_nonempty a
    let unmCol : (a : Fin M_c) → Fin (L a) → Color := fun a l =>
      if h : (⟨a, l⟩ : GridLeaf M_c L) ∉ P.marked then
        Classical.choose (hP_int a l h)
      else
        Classical.choose (h_ne_ex a)
    let cfg : Cfg := (P.marked, unmCol)
    have hunmCol_eq : ∀ a l (h : (⟨a, l⟩ : GridLeaf M_c L) ∉ P.marked),
        unmCol a l = Classical.choose (hP_int a l h) := by
      intro a l h
      dsimp [unmCol]
      exact dite_eq_left_of_eq_true (eq_true h)
    have hcfg_valid : ValidCfg cfg := by
      refine ⟨hP_marks, ?_, ?_⟩
      · intro a l hunm
        dsimp [cfg]
        rw [hunmCol_eq a l hunm]
        exact (Classical.choose_spec (hP_int a l hunm)).1
      · intro a l₁ l₂ hl₁₂ hunm
        have h1 := hunm l₁ le_rfl hl₁₂
        have h2 := hunm l₂ hl₁₂ le_rfl
        have hpeq := hP_run a l₁ l₂ hl₁₂ hunm
        dsimp [cfg]
        rw [hunmCol_eq a l₁ h1, hunmCol_eq a l₂ h2]
        let c₁ := Classical.choose (hP_int a l₁ h1)
        let c₂ := Classical.choose (hP_int a l₂ h2)
        have hc₁ : P.p a l₁ c₁ = if c₁ = c₁ then 1 else 0 :=
          (Classical.choose_spec (hP_int a l₁ h1)).2 c₁
        have hc₂ : P.p a l₂ c₁ = if c₁ = c₂ then 1 else 0 :=
          (Classical.choose_spec (hP_int a l₂ h2)).2 c₁
        rw [congrFun hpeq c₁] at hc₁
        rw [hc₁] at hc₂
        change c₁ = c₂
        by_cases hcc : c₁ = c₂
        · exact hcc
        · simp [hcc] at hc₂
    have hP_le_one : ∀ a l c, P.p a l c ≤ 1 := by
      intro a l c
      by_cases hc : c ∈ allowed a
      · rw [← hP_sum a l]
        exact Finset.single_le_sum (fun c' _ => hP_nn a l c') hc
      · rw [hP_supp a l c hc]; norm_num
    have hP_feas : P.p ∈ Feasible cfg := by
      refine ⟨fun a l c => ⟨hP_nn a l c, hP_le_one a l c⟩, hP_supp, hP_sum, ?_⟩
      intro a l hunm c
      change P.p a l c = if c = unmCol a l then 1 else 0
      simp only [hunmCol_eq a l hunm]
      exact (Classical.choose_spec (hP_int a l hunm)).2 c
    refine Set.mem_biUnion (@Finset.mem_filter Cfg ValidCfg (Classical.decPred ValidCfg) _ _
      |>.mpr ⟨Finset.mem_univ _, hcfg_valid⟩) ?_
    exact ⟨P.p, hP_feas, hP_vec⟩
  have hvSeq_tendsto : Tendsto vSeq atTop (nhds vTarget) := by
    have hpow_zero : Tendsto (fun s : ℕ => ((1 / 2 : ℝ) ^ s)) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hcoef_tendsto : ∀ (a : Fin M_c) (c : Color),
        Tendsto (fun s : ℕ => (mSeq s a c : ℝ) / ((2 : ℝ) ^ s)) atTop (nhds (p₀ a c)) := by
      intro a c
      rw [← tendsto_sub_nhds_zero_iff]
      have hrhs_tendsto :
          Tendsto (fun s : ℕ => ((allowed a).card : ℝ) * ((1 / 2 : ℝ) ^ s)) atTop (nhds 0) := by
        simpa using hpow_zero.const_mul ((allowed a).card : ℝ)
      refine squeeze_zero_norm (fun s => ?_) hrhs_tendsto
      rw [Real.norm_eq_abs]
      have herr := hmSeq_err s a c
      have heq : ((allowed a).card : ℝ) / ((2 : ℝ) ^ s) =
          ((allowed a).card : ℝ) * ((1 / 2 : ℝ) ^ s) := by
        rw [div_eq_mul_inv, one_div, inv_pow]
      linarith
    exact tendsto_sum_finset _ fun a _ =>
      tendsto_sum_finset _ fun l _ =>
        tendsto_sum_finset _ fun c _ =>
          (hcoef_tendsto a c).smul_const (vec a l c)
  have hvTarget_mem : vTarget ∈ BigImage := hBig_closed.mem_of_tendsto hvSeq_tendsto
    (Eventually.of_forall hvSeq_mem)
  rw [Set.mem_iUnion₂] at hvTarget_mem
  obtain ⟨cfg, hcfg_mem, p, hp_feas, hp_vec⟩ := hvTarget_mem
  rcases (@Finset.mem_filter Cfg ValidCfg (Classical.decPred ValidCfg) _ _ |>.mp hcfg_mem).2 with
    ⟨hcard, hunm_mem, hunm_run⟩
  rcases hp_feas with ⟨hp_icc, hp_supp, hp_sum, hp_unm⟩
  refine ⟨p, cfg.1, fun a l c => (hp_icc a l c).1, hp_supp, hp_sum, hp_vec, hcard, ?_, ?_⟩
  · intro a l hunm
    refine ⟨cfg.2 a l, hunm_mem a l hunm, ?_, ?_⟩
    · simpa using hp_unm a l hunm (cfg.2 a l)
    · intro c hne
      simpa [hne] using hp_unm a l hunm c
  · intro a l₁ l₂ hl₁₂ hunm
    have h1 := hunm l₁ le_rfl hl₁₂
    have h2 := hunm l₂ hl₁₂ le_rfl
    have hceq := hunm_run a l₁ l₂ hl₁₂ hunm
    funext c
    rw [hp_unm a l₁ h1 c, hp_unm a l₂ h2 c, hceq]

end PrivateGrid

/-! ## Part 2: Basic-Feasible-Solution Sparsification & Weighted-Median Bisection -/

section SparsificationAndMedian

/-- Positive support `{ c : Color | 0 < p A c }` of cell `A` under color rate table `p`. -/
noncomputable def rateSupp {M_cells : ℕ} {Color : Type*} [Fintype Color]
    (p : Fin M_cells → Color → ℝ) (A : Fin M_cells) : Finset Color :=
  @Finset.filter Color (fun c => 0 < p A c) (Classical.decPred _) Finset.univ

@[simp]
lemma mem_rateSupp {M_cells : ℕ} {Color : Type*} [Fintype Color]
    {p : Fin M_cells → Color → ℝ} {A : Fin M_cells} {c : Color} :
    c ∈ rateSupp p A ↔ 0 < p A c := by
  unfold rateSupp
  exact @Finset.mem_filter Color (fun c => 0 < p A c) (Classical.decPred _) Finset.univ c
    |>.trans (and_iff_right (Finset.mem_univ c))

lemma rateSupp_nonempty {M_cells : ℕ} {Color : Type*} [Fintype Color]
    {p : Fin M_cells → Color → ℝ} (A : Fin M_cells)
    (hnn : ∀ c, 0 ≤ p A c) (hsum : ∑ c : Color, p A c = 1) :
    (rateSupp p A).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hall : ∀ c : Color, p A c = 0 := by
    intro c
    have hnot : ¬ (0 < p A c) := by
      intro hpos
      have : c ∈ rateSupp p A := mem_rateSupp.mpr hpos
      rw [hempty] at this
      exact Finset.notMem_empty c this
    linarith [hnn c]
  have : (∑ c : Color, p A c) = 0 := Finset.sum_eq_zero fun c _ => hall c
  linarith

private noncomputable def totalSuppPairs {M_cells : ℕ} {Color : Type*} [Fintype Color]
    (p : Fin M_cells → Color → ℝ) : Finset (Fin M_cells × Color) :=
  @Finset.filter (Fin M_cells × Color) (fun x => 0 < p x.1 x.2) (Classical.decPred _) Finset.univ

private lemma mem_totalSuppPairs {M_cells : ℕ} {Color : Type*} [Fintype Color]
    {p : Fin M_cells → Color → ℝ} {x : Fin M_cells × Color} :
    x ∈ totalSuppPairs p ↔ 0 < p x.1 x.2 := by
  unfold totalSuppPairs
  exact @Finset.mem_filter (Fin M_cells × Color) (fun x => 0 < p x.1 x.2)
    (Classical.decPred _) Finset.univ x |>.trans (and_iff_right (Finset.mem_univ x))

private lemma card_totalSuppPairs {M_cells : ℕ} {Color : Type*} [Fintype Color]
    (p : Fin M_cells → Color → ℝ) :
    (totalSuppPairs p).card = ∑ A : Fin M_cells, (rateSupp p A).card := by
  unfold totalSuppPairs rateSupp
  rw [@Finset.card_filter _ _ (Classical.decPred _) Finset.univ, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [@Finset.card_filter _ _ (Classical.decPred _) Finset.univ]

/-- Single support-reduction step when `(totalSuppPairs p).card > M_cells + D`: a nonzero kernel
vector of the cell-sum and moment equations moves `p` to a strictly smaller support. -/
private lemma bfs_reduce_step {M_cells D : ℕ} {Color : Type*} [Fintype Color] [DecidableEq Color]
    (W : Fin D → Fin M_cells → Color → ℝ)
    (p : Fin M_cells → Color → ℝ)
    (hp_nn : ∀ A c, 0 ≤ p A c)
    (hp_sum : ∀ A, ∑ c : Color, p A c = 1)
    (hgt : M_cells + D < (totalSuppPairs p).card) :
    ∃ p' : Fin M_cells → Color → ℝ,
      (∀ A c, 0 ≤ p' A c) ∧
      (∀ A c, 0 < p' A c → 0 < p A c) ∧
      (∀ A, ∑ c : Color, p' A c = 1) ∧
      (∀ r : Fin D,
        ∑ A : Fin M_cells, ∑ c : Color, W r A c * p' A c =
          ∑ A : Fin M_cells, ∑ c : Color, W r A c * p A c) ∧
      (totalSuppPairs p').card < (totalSuppPairs p).card := by
  let S := totalSuppPairs p
  let Φ : (S → ℝ) →ₗ[ℝ] ((Fin M_cells → ℝ) × (Fin D → ℝ)) :=
    { toFun := fun δ =>
        (fun A => ∑ x : S, if x.1.1 = A then δ x else 0,
         fun r => ∑ x : S, W r x.1.1 x.1.2 * δ x)
      map_add' := fun δ₁ δ₂ => by
        ext A
        · simp only [Prod.fst_add, Pi.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs <;> ring
        · simp only [Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
      map_smul' := fun t δ => by
        ext A
        · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs <;> ring
        · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring }
  have hdom_dim : Module.finrank ℝ (S → ℝ) = S.card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  have hcod_dim : Module.finrank ℝ ((Fin M_cells → ℝ) × (Fin D → ℝ)) = M_cells + D := by
    rw [Module.finrank_prod, Module.finrank_fin_fun ℝ, Module.finrank_fin_fun ℝ]
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Φ) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hdom_dim] at hrk
    have hle : Module.finrank ℝ (LinearMap.range Φ) ≤ M_cells + D := by
      rw [← hcod_dim]
      exact Submodule.finrank_le (LinearMap.range Φ)
    have hgt' : M_cells + D < S.card := hgt
    omega
  have hker_ne_bot : LinearMap.ker Φ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨δ₀, hδ₀_ker, hδ₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have hex_nz : ∃ x₀ : S, δ₀ x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hδ₀_ne (funext hall)
  obtain ⟨x₀, hx₀_ne⟩ := hex_nz
  let δ : S → ℝ := if 0 < δ₀ x₀ then -δ₀ else δ₀
  have hδ_ker : δ ∈ LinearMap.ker Φ := by
    dsimp [δ]
    split_ifs
    · exact Submodule.neg_mem _ hδ₀_ker
    · exact hδ₀_ker
  have hδ_neg : δ x₀ < 0 := by
    dsimp [δ]
    split_ifs with hpos
    · simp; linarith
    · exact lt_of_le_of_ne (le_of_not_gt hpos) hx₀_ne
  let d_ext : Fin M_cells → Color → ℝ := fun A c =>
    if h : (A, c) ∈ S then δ ⟨(A, c), h⟩ else 0
  have hd_in : ∀ (x : S), d_ext x.1.1 x.1.2 = δ x := by
    rintro ⟨⟨A, c⟩, hmem⟩
    dsimp [d_ext]
    exact dite_eq_left_of_eq_true (eq_true hmem)
  have hd_out : ∀ A c, (A, c) ∉ S → d_ext A c = 0 := by
    intro A c hnot
    dsimp [d_ext]
    exact dite_eq_right_of_eq_false (eq_false hnot)
  have hd_cell_sum : ∀ A : Fin M_cells, ∑ c : Color, d_ext A c = 0 := by
    intro A
    have hker1 : (∑ x : S, if x.1.1 = A then δ x else 0) = 0 :=
      congrFun (congrArg Prod.fst (LinearMap.mem_ker.mp hδ_ker)) A
    have h1 : (∑ x : S, if x.1.1 = A then δ x else 0) =
        ∑ x ∈ S, if x.1 = A then d_ext x.1 x.2 else 0 := by
      rw [← Finset.sum_attach S (fun x => if x.1 = A then d_ext x.1 x.2 else 0)]
      refine Finset.sum_bij (fun x _ => x) (fun _ _ => Finset.mem_attach _ _)
        (fun _ _ _ _ h => h) (fun x _ => ⟨x, Finset.mem_univ _, rfl⟩) fun x _ => ?_
      rw [hd_in x]
    rw [h1] at hker1
    have h2 : (∑ x ∈ S, if x.1 = A then d_ext x.1 x.2 else 0) =
        ∑ x : Fin M_cells × Color, if x.1 = A then d_ext x.1 x.2 else 0 := by
      refine Finset.sum_subset (Finset.subset_univ S) fun x _ hnot => ?_
      rcases x with ⟨A', c'⟩
      rw [hd_out A' c' hnot, ite_self]
    rw [h2, Fintype.sum_prod_type] at hker1
    rw [Finset.sum_eq_single A] at hker1
    · simpa using hker1
    · intro A' _ hne; simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ A))
  have hd_mom_sum : ∀ r : Fin D, ∑ A : Fin M_cells, ∑ c : Color, W r A c * d_ext A c = 0 := by
    intro r
    have hker2 : (∑ x : S, W r x.1.1 x.1.2 * δ x) = 0 :=
      congrFun (congrArg Prod.snd (LinearMap.mem_ker.mp hδ_ker)) r
    have h1 : (∑ x : S, W r x.1.1 x.1.2 * δ x) =
        ∑ x ∈ S, W r x.1 x.2 * d_ext x.1 x.2 := by
      rw [← Finset.sum_attach S (fun x => W r x.1 x.2 * d_ext x.1 x.2)]
      refine Finset.sum_bij (fun x _ => x) (fun _ _ => Finset.mem_attach _ _)
        (fun _ _ _ _ h => h) (fun x _ => ⟨x, Finset.mem_univ _, rfl⟩) fun x _ => ?_
      rw [hd_in x]
    rw [h1] at hker2
    have h2 : (∑ x ∈ S, W r x.1 x.2 * d_ext x.1 x.2) =
        ∑ x : Fin M_cells × Color, W r x.1 x.2 * d_ext x.1 x.2 := by
      refine Finset.sum_subset (Finset.subset_univ S) fun x _ hnot => ?_
      rcases x with ⟨A', c'⟩
      rw [hd_out A' c' hnot, mul_zero]
    rw [h2, Fintype.sum_prod_type] at hker2
    exact hker2
  let NegPred : Fin M_cells × Color → Prop := fun y => d_ext y.1 y.2 < 0
  let NegSet : Finset (Fin M_cells × Color) :=
    @Finset.filter _ NegPred (Classical.decPred NegPred) S
  have hmem_Neg : ∀ {y}, y ∈ NegSet ↔ y ∈ S ∧ d_ext y.1 y.2 < 0 :=
    fun {y} => @Finset.mem_filter _ NegPred (Classical.decPred NegPred) S y
  have hNeg_ne : NegSet.Nonempty := by
    refine ⟨x₀.1, hmem_Neg.mpr ⟨x₀.2, ?_⟩⟩
    rw [hd_in x₀]
    exact hδ_neg
  let ratio : Fin M_cells × Color → ℝ := fun y => p y.1 y.2 / (-d_ext y.1 y.2)
  obtain ⟨y_min, hy_min_mem, hy_min_le⟩ := Finset.exists_min_image NegSet ratio hNeg_ne
  rcases hmem_Neg.mp hy_min_mem with ⟨hy_min_S, hy_min_neg⟩
  let t : ℝ := ratio y_min
  have ht_pos : 0 < t :=
    div_pos (mem_totalSuppPairs.mp hy_min_S) (neg_pos.mpr hy_min_neg)
  let p' : Fin M_cells → Color → ℝ := fun A c => p A c + t * d_ext A c
  have hp'_nn : ∀ A c, 0 ≤ p' A c := by
    intro A c
    dsimp [p']
    by_cases hS : (A, c) ∈ S
    · by_cases hdneg : d_ext A c < 0
      · have hmem : (A, c) ∈ NegSet := hmem_Neg.mpr ⟨hS, hdneg⟩
        have htle : t ≤ p A c / (-d_ext A c) := hy_min_le (A, c) hmem
        have hpos : 0 < -d_ext A c := neg_pos.mpr hdneg
        have hmul : t * (-d_ext A c) ≤ p A c := (le_div_iff₀ hpos).mp htle
        linarith
      · push Not at hdneg
        have : 0 ≤ t * d_ext A c := mul_nonneg ht_pos.le hdneg
        linarith [hp_nn A c]
    · have hp0 : p A c = 0 := by
        have hnot : ¬ (0 < p A c) := fun h => hS (mem_totalSuppPairs.mpr h)
        linarith [hp_nn A c]
      rw [hp0, hd_out A c hS]
      norm_num
  have hp'_supp : ∀ A c, 0 < p' A c → 0 < p A c := by
    intro A c hpos'
    by_contra hnot
    have hnotS : (A, c) ∉ S := fun h => hnot (mem_totalSuppPairs.mp h)
    have hp0 : p A c = 0 := le_antisymm (le_of_not_gt hnot) (hp_nn A c)
    have hp'0 : p' A c = 0 := by dsimp [p']; rw [hp0, hd_out A c hnotS]; ring
    linarith
  have hp'_ymin_zero : p' y_min.1 y_min.2 = 0 := by
    dsimp [p', t, ratio]
    have hne : -d_ext y_min.1 y_min.2 ≠ 0 := by linarith
    have hmul := div_mul_cancel₀ (p y_min.1 y_min.2) hne
    linarith
  have hp'_sum : ∀ A, ∑ c : Color, p' A c = 1 := by
    intro A
    dsimp [p']
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum A, hd_cell_sum A, mul_zero, add_zero]
  have hp'_mom : ∀ r : Fin D,
      ∑ A : Fin M_cells, ∑ c : Color, W r A c * p' A c =
        ∑ A : Fin M_cells, ∑ c : Color, W r A c * p A c := by
    intro r
    have hlin : (∑ A : Fin M_cells, ∑ c : Color, W r A c * p' A c) =
        (∑ A : Fin M_cells, ∑ c : Color, W r A c * p A c) +
          t * (∑ A : Fin M_cells, ∑ c : Color, W r A c * d_ext A c) := by
      dsimp [p']
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [hlin, hd_mom_sum r, mul_zero, add_zero]
  have hcard_lt : (totalSuppPairs p').card < S.card := by
    refine Finset.card_lt_card ⟨?_, ?_⟩
    · intro x hx
      exact mem_totalSuppPairs.mpr (hp'_supp x.1 x.2 (mem_totalSuppPairs.mp hx))
    · intro hsub
      have hy_in : y_min ∈ totalSuppPairs p' := hsub hy_min_S
      have hpos := mem_totalSuppPairs.mp hy_in
      linarith [hp'_ymin_zero]
  exact ⟨p', hp'_nn, hp'_supp, hp'_sum, hp'_mom, hcard_lt⟩

/-- **Basic-Feasible-Solution (Vertex) Rate Sparsification** (Appendix A.4, p. 26, lines 1361–1365):
Given `M_cells` cells, nonnegative color rates `p` summing to `1` on every cell, and `D` linear
moment weights `W`, there exist nonnegative color rates `p'` supported inside `p`'s support,
summing to `1` on every cell, and preserving all `D` linear moments, such that
`∑ A, (|rateSupp p' A| - 1) ≤ D` — hence at most `D` cells are fractional (`2 ≤ |rateSupp p' A|`)
and the fractional cells have at most `2 * D` supported cell-color pairs in total. -/
theorem bfs_rate_sparsification {M_cells D : ℕ} {Color : Type*} [Fintype Color] [DecidableEq Color]
    (W : Fin D → Fin M_cells → Color → ℝ)
    (p : Fin M_cells → Color → ℝ)
    (hp_nn : ∀ A c, 0 ≤ p A c)
    (hp_sum : ∀ A, ∑ c : Color, p A c = 1) :
    ∃ p' : Fin M_cells → Color → ℝ,
      (∀ A c, 0 ≤ p' A c) ∧
      (∀ A c, 0 < p' A c → 0 < p A c) ∧
      (∀ A, ∑ c : Color, p' A c = 1) ∧
      (∀ r : Fin D,
        ∑ A : Fin M_cells, ∑ c : Color, W r A c * p' A c =
          ∑ A : Fin M_cells, ∑ c : Color, W r A c * p A c) ∧
      (∀ A, 1 ≤ (rateSupp p' A).card) ∧
      (∑ A : Fin M_cells, ((rateSupp p' A).card - 1) ≤ D) ∧
      ((@Finset.filter (Fin M_cells) (fun A => 2 ≤ (rateSupp p' A).card)
        (Classical.decPred _) Finset.univ).card ≤ D) ∧
      (∑ A ∈ @Finset.filter (Fin M_cells) (fun A => 2 ≤ (rateSupp p' A).card)
        (Classical.decPred _) Finset.univ, (rateSupp p' A).card ≤ 2 * D) := by
  suffices ∀ (N : ℕ) (q : Fin M_cells → Color → ℝ),
      (totalSuppPairs q).card = N →
      (∀ A c, 0 ≤ q A c) →
      (∀ A, ∑ c : Color, q A c = 1) →
      ∃ p' : Fin M_cells → Color → ℝ,
        (∀ A c, 0 ≤ p' A c) ∧
        (∀ A c, 0 < p' A c → 0 < q A c) ∧
        (∀ A, ∑ c : Color, p' A c = 1) ∧
        (∀ r : Fin D,
          ∑ A : Fin M_cells, ∑ c : Color, W r A c * p' A c =
            ∑ A : Fin M_cells, ∑ c : Color, W r A c * q A c) ∧
        (totalSuppPairs p').card ≤ M_cells + D by
    obtain ⟨p', hp'_nn, hp'_supp, hp'_sum, hp'_mom, hcard_le⟩ :=
      this (totalSuppPairs p).card p rfl hp_nn hp_sum
    have hcard_ge1 : ∀ A : Fin M_cells, 1 ≤ (rateSupp p' A).card :=
      fun A => Finset.Nonempty.card_pos (rateSupp_nonempty A (hp'_nn A) (hp'_sum A))
    have hsum_sub_one : ∑ A : Fin M_cells, ((rateSupp p' A).card - 1) ≤ D := by
      have hadd : (∑ A : Fin M_cells, ((rateSupp p' A).card - 1)) +
          (∑ _A : Fin M_cells, 1) = ∑ A : Fin M_cells, (rateSupp p' A).card := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun A _ => ?_
        have := hcard_ge1 A
        omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hadd
      rw [card_totalSuppPairs] at hcard_le
      omega
    let Frac := @Finset.filter (Fin M_cells) (fun A => 2 ≤ (rateSupp p' A).card)
      (Classical.decPred _) Finset.univ
    have hmem_Frac : ∀ {A}, A ∈ Frac ↔ 2 ≤ (rateSupp p' A).card :=
      fun {A} => @Finset.mem_filter (Fin M_cells) (fun A => 2 ≤ (rateSupp p' A).card)
        (Classical.decPred _) Finset.univ A |>.trans (and_iff_right (Finset.mem_univ A))
    have hfrac_sub_le : ∑ A ∈ Frac, ((rateSupp p' A).card - 1) ≤ D :=
      le_trans (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) hsum_sub_one
    have hfrac_card : Frac.card ≤ D := by
      calc Frac.card
          = ∑ _A ∈ Frac, 1 := by simp
        _ ≤ ∑ A ∈ Frac, ((rateSupp p' A).card - 1) := by
            refine Finset.sum_le_sum fun A hA => ?_
            have := hmem_Frac.mp hA
            omega
        _ ≤ D := hfrac_sub_le
    have hfrac_tot : ∑ A ∈ Frac, (rateSupp p' A).card ≤ 2 * D := by
      calc ∑ A ∈ Frac, (rateSupp p' A).card
          ≤ ∑ A ∈ Frac, 2 * ((rateSupp p' A).card - 1) := by
            refine Finset.sum_le_sum fun A hA => ?_
            have := hmem_Frac.mp hA
            omega
        _ = 2 * ∑ A ∈ Frac, ((rateSupp p' A).card - 1) := by rw [← Finset.mul_sum]
        _ ≤ 2 * D := Nat.mul_le_mul_left 2 hfrac_sub_le
    exact ⟨p', hp'_nn, hp'_supp, hp'_sum, hp'_mom, hcard_ge1, hsum_sub_one, hfrac_card, hfrac_tot⟩
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
      intro q hN hq_nn hq_sum
      by_cases hle : (totalSuppPairs q).card ≤ M_cells + D
      · exact ⟨q, hq_nn, fun _ _ h => h, hq_sum, fun _ => rfl, hle⟩
      · push Not at hle
        obtain ⟨q₁, hq₁_nn, hq₁_supp, hq₁_sum, hq₁_mom, hq₁_lt⟩ :=
          bfs_reduce_step W q hq_nn hq_sum hle
        rw [hN] at hq₁_lt
        obtain ⟨p', hp'_nn, hp'_supp, hp'_sum, hp'_mom, hp'_le⟩ :=
          ih (totalSuppPairs q₁).card hq₁_lt q₁ rfl hq₁_nn hq₁_sum
        exact ⟨p', hp'_nn, fun A c h => hq₁_supp A c (hp'_supp A c h), hp'_sum,
          fun r => (hp'_mom r).trans (hq₁_mom r), hp'_le⟩

/-! ### Chart Cells, Sequential `RWTree` Batching, and Weighted-Median Bisection -/

/-- A chart cell `(a, b, rc)` representing `[a, b]` when `rc = true` and `[a, b)` when
`rc = false`. Splitting `(a, b, rc)` at any `x ∈ [a, b]` yields two set-theoretically disjoint
child cells `(a, x, false)` and `(x, b, rc)` partitioning `(a, b, rc)`. -/
structure ChartCell where
  a : ℝ
  b : ℝ
  rc : Bool

namespace ChartCell

/-- Underlying subset `[a, b]` or `[a, b)` of `ℝ`. -/
def toSet (C : ChartCell) : Set ℝ :=
  if C.rc then Set.Icc C.a C.b else Set.Ico C.a C.b

/-- Endpoint validity `0 ≤ a ≤ b ≤ 1`. -/
def Valid (C : ChartCell) : Prop :=
  0 ≤ C.a ∧ C.a ≤ C.b ∧ C.b ≤ 1

/-- Left child `[a, x)` obtained by splitting `C` at `x`. -/
def splitLeft (C : ChartCell) (x : ℝ) : ChartCell :=
  ⟨C.a, x, false⟩

/-- Right child `[x, b]` or `[x, b)` obtained by splitting `C` at `x`. -/
def splitRight (C : ChartCell) (x : ℝ) : ChartCell :=
  ⟨x, C.b, C.rc⟩

@[simp] lemma splitLeft_a (C : ChartCell) (x : ℝ) : (C.splitLeft x).a = C.a := rfl
@[simp] lemma splitLeft_b (C : ChartCell) (x : ℝ) : (C.splitLeft x).b = x := rfl
@[simp] lemma splitLeft_rc (C : ChartCell) (x : ℝ) : (C.splitLeft x).rc = false := rfl
@[simp] lemma splitRight_a (C : ChartCell) (x : ℝ) : (C.splitRight x).a = x := rfl
@[simp] lemma splitRight_b (C : ChartCell) (x : ℝ) : (C.splitRight x).b = C.b := rfl
@[simp] lemma splitRight_rc (C : ChartCell) (x : ℝ) : (C.splitRight x).rc = C.rc := rfl
@[simp] lemma splitRight_self_a (C : ChartCell) : C.splitRight C.a = C := by cases C; rfl

lemma Valid.isCakeInterval {C : ChartCell} (hC : C.Valid) : IsCakeInterval C.toSet := by
  rcases hC with ⟨ha0, _, hb1⟩
  unfold toSet IsCakeInterval Cake
  cases C.rc
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun x hx => ⟨le_trans ha0 hx.1, le_trans hx.2.le hb1⟩,
      C.a, C.b, Or.inr (Or.inl rfl)⟩
  · simp only [↓reduceIte]
    exact ⟨fun x hx => ⟨le_trans ha0 hx.1, le_trans hx.2 hb1⟩,
      C.a, C.b, Or.inl rfl⟩

lemma Valid.measurableSet {C : ChartCell} (hC : C.Valid) : MeasurableSet C.toSet :=
  hC.isCakeInterval.measurableSet

lemma val_eq_Icc (v : CakeValuation) (C : ChartCell) (hab : C.a ≤ C.b) :
    v.val C.toSet = v.val (Set.Icc C.a C.b) := by
  unfold toSet
  cases C.rc
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hunion : Set.Icc C.a C.b = Set.Ico C.a C.b ∪ {C.b} :=
      (Set.Ico_union_right hab).symm
    have hdisj : Disjoint (Set.Ico C.a C.b) {C.b} := by
      rw [Set.disjoint_singleton_right]
      intro h; exact lt_irrefl C.b h.2
    rw [hunion, v.val_union_disjoint hdisj (measurableSet_singleton C.b),
      v.val_singleton, add_zero]
  · simp

lemma val_splitLeft_eq_Icc (v : CakeValuation) (C : ChartCell) {x : ℝ} (hax : C.a ≤ x) :
    v.val (C.splitLeft x).toSet = v.val (Set.Icc C.a x) :=
  val_eq_Icc v (C.splitLeft x) hax

lemma val_splitRight_eq_Icc (v : CakeValuation) (C : ChartCell) {x : ℝ} (hxb : x ≤ C.b) :
    v.val (C.splitRight x).toSet = v.val (Set.Icc x C.b) :=
  val_eq_Icc v (C.splitRight x) hxb

lemma Valid.splitLeft {C : ChartCell} (hC : C.Valid) {x : ℝ} (hax : C.a ≤ x) (hxb : x ≤ C.b) :
    (C.splitLeft x).Valid :=
  ⟨hC.1, hax, le_trans hxb hC.2.2⟩

lemma Valid.splitRight {C : ChartCell} (hC : C.Valid) {x : ℝ} (hax : C.a ≤ x) (hxb : x ≤ C.b) :
    (C.splitRight x).Valid :=
  ⟨le_trans hC.1 hax, hxb, hC.2.2⟩

lemma disjoint_split (C : ChartCell) (x : ℝ) :
    Disjoint (C.splitLeft x).toSet (C.splitRight x).toSet := by
  rw [Set.disjoint_left]
  intro y hyL hyR
  have hy1 : y < x := by
    simpa [splitLeft, toSet] using hyL.2
  have hy2 : x ≤ y := by
    unfold splitRight toSet at hyR
    cases hrc : C.rc <;> simp [hrc] at hyR <;> exact hyR.1
  linarith

lemma split_union_eq {C : ChartCell} {x : ℝ} (hax : C.a ≤ x) (hxb : x ≤ C.b) :
    (C.splitLeft x).toSet ∪ (C.splitRight x).toSet = C.toSet := by
  unfold splitLeft splitRight toSet
  cases C.rc
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Set.Ico_union_Ico_eq_Ico hax hxb
  · simp only [↓reduceIte]
    exact Set.Ico_union_Icc_eq_Icc hax hxb

lemma val_split_add (v : CakeValuation) {C : ChartCell} (hC : C.Valid) {x : ℝ}
    (hax : C.a ≤ x) (hxb : x ≤ C.b) :
    v.val (C.splitLeft x).toSet + v.val (C.splitRight x).toSet = v.val C.toSet := by
  rw [← v.val_union_disjoint (C.disjoint_split x) (hC.splitRight hax hxb).measurableSet,
    C.split_union_eq hax hxb]

end ChartCell

/-- Run a single-item `RWTree` action `f a` sequentially over elements `a ∈ xs` belonging to `S`,
updating a lookup table starting from `dflt`. -/
def runOnList {n : ℕ} {α β : Type} [DecidableEq α]
    (S : Finset α) (dflt : α → β) (f : α → RWTree n β) :
    List α → RWTree n (α → β)
  | [] => .pure dflt
  | a :: rest =>
      if a ∈ S then
        (f a).bind fun y =>
          (runOnList S dflt f rest).map fun g x => if x = a then y else g x
      else
        runOnList S dflt f rest

lemma spec_runOnList {n : ℕ} {V : Fin n → CakeValuation} {α β : Type} [DecidableEq α]
    (S : Finset α) (dflt : α → β) (f : α → RWTree n β)
    (post : α → β → Prop) (q : ℕ)
    (hf : ∀ a ∈ S, RWTree.Spec V (post a) q (f a)) :
    ∀ (xs : List α), xs.Nodup →
      RWTree.Spec V
        (fun g => (∀ a ∈ xs, a ∈ S → post a (g a)) ∧ (∀ a, a ∉ xs ∨ a ∉ S → g a = dflt a))
        (q * (xs.filter (· ∈ S)).length)
        (runOnList S dflt f xs)
  | [], _ => by
      simp only [runOnList, List.filter_nil, List.length_nil, mul_zero]
      exact .pure ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ _ => rfl⟩
  | a :: rest, hnodup => by
      rcases List.nodup_cons.mp hnodup with ⟨ha_not_rest, hnodup_rest⟩
      dsimp [runOnList]
      by_cases haS : a ∈ S
      · simp only [haS, ↓reduceIte]
        have hbud : q + (q * (rest.filter (· ∈ S)).length + 0) ≤
            q * ((a :: rest).filter (· ∈ S)).length := by
          have hflt : (a :: rest).filter (· ∈ S) = a :: rest.filter (· ∈ S) :=
            List.filter_cons_of_pos (decide_eq_true haS)
          rw [hflt, List.length_cons, Nat.mul_succ]
          omega
        refine ((hf a haS).bind fun y hy => ?_).mono_budget hbud
        dsimp [RWTree.map]
        refine (spec_runOnList S dflt f post q hf rest hnodup_rest).bind (q₂ := 0) fun g hg => ?_
        refine .pure ⟨?_, ?_⟩
        · intro x hx hxS
          rcases List.mem_cons.mp hx with rfl | hx_rest
          · simpa using hy
          · have hxa : x ≠ a := fun h => ha_not_rest (h ▸ hx_rest)
            simpa [hxa] using hg.1 x hx_rest hxS
        · intro x hnot
          have hxa : x ≠ a := by
            rcases hnot with hnot_cons | hnot_S
            · exact fun h => hnot_cons (List.mem_cons.mpr (Or.inl h))
            · exact fun h => hnot_S (h ▸ haS)
          simp only [hxa, ↓reduceIte]
          apply hg.2 x
          rcases hnot with hnot_cons | hnot_S
          · exact Or.inl fun hr => hnot_cons (List.mem_cons.mpr (Or.inr hr))
          · exact Or.inr hnot_S
      · simp only [haS, ↓reduceIte]
        have hbud : q * (rest.filter (· ∈ S)).length ≤
            q * ((a :: rest).filter (· ∈ S)).length := by
          have hflt : (a :: rest).filter (· ∈ S) = rest.filter (· ∈ S) :=
            List.filter_cons_of_neg (by simpa using haS)
          rw [hflt]
        refine ((spec_runOnList S dflt f post q hf rest hnodup_rest).mono_post ?_).mono_budget hbud
        rintro g ⟨hg1, hg2⟩
        refine ⟨?_, ?_⟩
        · intro x hx hxS
          rcases List.mem_cons.mp hx with rfl | hx_rest
          · exact False.elim (haS hxS)
          · exact hg1 x hx_rest hxS
        · intro x hnot
          apply hg2 x
          rcases hnot with hnot_cons | hnot_S
          · exact Or.inl fun hr => hnot_cons (List.mem_cons.mpr (Or.inr hr))
          · exact Or.inr hnot_S

/-- Run a single-buyer or per-index `RWTree` action `f i` sequentially across all `i ∈ S`
(in increasing order of `Fin k`), using at most `q * S.card` queries. -/
def runOnFinset {n k : ℕ} {β : Type}
    (S : Finset (Fin k)) (dflt : Fin k → β) (f : Fin k → RWTree n β) :
    RWTree n (Fin k → β) :=
  runOnList S dflt f (List.finRange k)

lemma spec_runOnFinset {n k : ℕ} {V : Fin n → CakeValuation} {β : Type}
    (S : Finset (Fin k)) (dflt : Fin k → β) (f : Fin k → RWTree n β)
    (post : Fin k → β → Prop) (q : ℕ)
    (hf : ∀ i ∈ S, RWTree.Spec V (post i) q (f i)) :
    RWTree.Spec V
      (fun g => (∀ i ∈ S, post i (g i)) ∧ (∀ i ∉ S, g i = dflt i))
      (q * S.card)
      (runOnFinset S dflt f) := by
  have hlen : ((List.finRange k).filter (· ∈ S)).length = S.card := by
    have hnodup : ((List.finRange k).filter (· ∈ S)).Nodup :=
      (List.nodup_finRange k).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext i
    simp
  rw [← hlen]
  refine (spec_runOnList S dflt f post q hf (List.finRange k) (List.nodup_finRange k)).mono_post ?_
  rintro g ⟨hg1, hg2⟩
  exact ⟨fun i hi => hg1 i (List.mem_finRange i) hi, fun i hi => hg2 i (Or.inr hi)⟩

/-- Pure weighted-median selection: given a nonempty finite set `posAct` of nonnegative weights `w`
and marks `x : α → ℝ`, returns an index `j_med ∈ posAct` whose mark `x_med = x j_med` has at least
half the total weight on `{ i ∈ posAct | x i ≤ x_med }` AND at least half the total weight on
`{ i ∈ posAct | x_med ≤ x i }` (even in the presence of tied marks). -/
private noncomputable def pickWeightedMedianIdx {α : Type*}
    (posAct : Finset α) (hpos_ne : posAct.Nonempty)
    (w : α → ℝ) (x : α → ℝ) : α :=
  let W_tot := ∑ i ∈ posAct, w i
  let cumLe : ℝ → ℝ := fun y =>
    ∑ i ∈ @Finset.filter α (fun i => x i ≤ y) (Classical.decPred _) posAct, w i
  let S_med := @Finset.filter α (fun j => W_tot / 2 ≤ cumLe (x j)) (Classical.decPred _) posAct
  if hS : S_med.Nonempty then
    (Finset.exists_min_image S_med x hS).choose
  else
    hpos_ne.choose

private lemma pickWeightedMedianIdx_spec {α : Type*}
    (posAct : Finset α) (hpos_ne : posAct.Nonempty)
    (w : α → ℝ) (hw : ∀ i ∈ posAct, 0 ≤ w i) (x : α → ℝ) :
    let j_med := pickWeightedMedianIdx posAct hpos_ne w x
    j_med ∈ posAct ∧
    (∑ i ∈ posAct, w i) / 2 ≤
      (∑ i ∈ @Finset.filter α (fun i => x i ≤ x j_med) (Classical.decPred _) posAct, w i) ∧
    (∑ i ∈ posAct, w i) / 2 ≤
      (∑ i ∈ @Finset.filter α (fun i => x j_med ≤ x i) (Classical.decPred _) posAct, w i) := by
  let W_tot := ∑ i ∈ posAct, w i
  have hW_nn : 0 ≤ W_tot := Finset.sum_nonneg hw
  let cumLe : ℝ → ℝ := fun y =>
    ∑ i ∈ @Finset.filter α (fun i => x i ≤ y) (Classical.decPred _) posAct, w i
  let S_med := @Finset.filter α (fun j => W_tot / 2 ≤ cumLe (x j)) (Classical.decPred _) posAct
  have hmem_S : ∀ {j}, j ∈ S_med ↔ j ∈ posAct ∧ W_tot / 2 ≤ cumLe (x j) :=
    fun {j} => @Finset.mem_filter α _ (Classical.decPred _) posAct j
  have hS_ne : S_med.Nonempty := by
    obtain ⟨j_max, hj_max_mem, hj_max⟩ := Finset.exists_max_image posAct x hpos_ne
    refine ⟨j_max, hmem_S.mpr ⟨hj_max_mem, ?_⟩⟩
    have hall : @Finset.filter α (fun i => x i ≤ x j_max) (Classical.decPred _) posAct = posAct := by
      ext i
      exact ⟨fun h => (@Finset.mem_filter α _ (Classical.decPred _) posAct i).mp h |>.1,
        fun hi => (@Finset.mem_filter α _ (Classical.decPred _) posAct i).mpr ⟨hi, hj_max i hi⟩⟩
    dsimp [cumLe, W_tot]
    rw [hall]
    linarith
  have hj_eq : pickWeightedMedianIdx posAct hpos_ne w x =
      (Finset.exists_min_image S_med x hS_ne).choose := by
    unfold pickWeightedMedianIdx
    exact dite_eq_left_of_eq_true (eq_true hS_ne)
  set j_med := pickWeightedMedianIdx posAct hpos_ne w x
  have hmin_spec := (Finset.exists_min_image S_med x hS_ne).choose_spec
  rw [← hj_eq] at hmin_spec
  rcases hmin_spec with ⟨hj_S, hj_min⟩
  rcases hmem_S.mp hj_S with ⟨hj_pos, hle_half⟩
  refine ⟨hj_pos, hle_half, ?_⟩
  let LtSet := @Finset.filter α (fun i => x i < x j_med) (Classical.decPred _) posAct
  let GeSet := @Finset.filter α (fun i => x j_med ≤ x i) (Classical.decPred _) posAct
  have hmem_Lt : ∀ {i}, i ∈ LtSet ↔ i ∈ posAct ∧ x i < x j_med :=
    fun {i} => @Finset.mem_filter α _ (Classical.decPred _) posAct i
  have hmem_Ge : ∀ {i}, i ∈ GeSet ↔ i ∈ posAct ∧ x j_med ≤ x i :=
    fun {i} => @Finset.mem_filter α _ (Classical.decPred _) posAct i
  have hsplit : (∑ i ∈ LtSet, w i) + (∑ i ∈ GeSet, w i) = W_tot := by
    classical
    have hdisj : Disjoint LtSet GeSet := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      linarith [(hmem_Lt.mp h1).2, (hmem_Ge.mp h2).2]
    have hunion : LtSet ∪ GeSet = posAct := by
      ext i
      simp only [Finset.mem_union, hmem_Lt, hmem_Ge]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hi
        rcases lt_or_ge (x i) (x j_med) with hlt | hge
        · exact Or.inl ⟨hi, hlt⟩
        · exact Or.inr ⟨hi, hge⟩
    rw [← Finset.sum_union hdisj, hunion]
  have hLt_le : (∑ i ∈ LtSet, w i) ≤ W_tot / 2 := by
    by_cases hLt_ne : LtSet.Nonempty
    · obtain ⟨j_prev, hj_prev_mem, hj_prev_max⟩ := Finset.exists_max_image LtSet x hLt_ne
      rcases hmem_Lt.mp hj_prev_mem with ⟨hj_prev_pos, hj_prev_lt⟩
      have hLt_eq : LtSet =
          @Finset.filter α (fun i => x i ≤ x j_prev) (Classical.decPred _) posAct := by
        ext i
        rw [hmem_Lt, @Finset.mem_filter α _ (Classical.decPred _) posAct i]
        constructor
        · intro ⟨hi, hlt⟩
          exact ⟨hi, hj_prev_max i (hmem_Lt.mpr ⟨hi, hlt⟩)⟩
        · intro ⟨hi, hle⟩
          exact ⟨hi, lt_of_le_of_lt hle hj_prev_lt⟩
      have hnot_S : j_prev ∉ S_med := by
        intro hS'
        linarith [hj_min j_prev hS']
      have hnot_ge : ¬ (W_tot / 2 ≤ cumLe (x j_prev)) :=
        fun hge => hnot_S (hmem_S.mpr ⟨hj_prev_pos, hge⟩)
      dsimp [cumLe] at hnot_ge
      rw [hLt_eq]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hLt_ne, Finset.sum_empty]
      linarith
  change W_tot / 2 ≤ ∑ i ∈ GeSet, w i
  linarith

/-- Weighted-median bisection step with active child readings in `RWTree` (lines 1368–1372):
given `k` participating buyers `buyers : Fin k → Fin n` with nonnegative row scales `rowScale`,
an active reader subset `act : Finset (Fin k)`, a valid cell `C`, and known raw cell readings
`w_raw : Fin k → ℝ` on `act`, asks each positive active reader for a half-value mark (`≤ act.card`
cut queries), splits `C` at the weighted median `x_med ∈ [C.a, C.b]`, and reads the children in
`act` (`≤ act.card` eval queries), returning `(x_med, childL, childR, wL_raw, wR_raw)`. -/
noncomputable def weightedMedianBisectAndRead {n k : ℕ}
    (buyers : Fin k → Fin n) (rowScale : Fin k → ℝ)
    (act : Finset (Fin k)) (C : ChartCell) (w_raw : Fin k → ℝ) :
    RWTree n (ℝ × ChartCell × ChartCell × (Fin k → ℝ) × (Fin k → ℝ)) :=
  let w_scaled : Fin k → ℝ := fun i => rowScale i * w_raw i
  let posAct : Finset (Fin k) :=
    @Finset.filter (Fin k) (fun i => 0 < w_scaled i) (Classical.decPred _) act
  if hpos : posAct.Nonempty then
    (runOnFinset posAct (fun _ => C.a)
      (fun i => RWTree.askCut (buyers i) C.a (w_raw i / 2))).bind fun marks =>
      let j_med := pickWeightedMedianIdx posAct hpos w_scaled marks
      let x_med := min C.b (max C.a (marks j_med))
      let childL := C.splitLeft x_med
      let childR := C.splitRight x_med
      (runOnFinset act (fun _ => 0)
        (fun i => RWTree.askEval (buyers i) C.a x_med)).map fun evals =>
        (x_med, childL, childR, evals, fun i => if i ∈ act then w_raw i - evals i else 0)
  else
    .pure (C.a, C.splitLeft C.a, C.splitRight C.a, fun _ => 0, w_raw)

/-- **Weighted-Median Bisection Theorem (`RWTree.Spec`)** (Appendix A.4, p. 26, lines 1368–1372):
For *every* legal Robertson–Webb cut reply (including zero-value plateaus), splitting `C` via
`weightedMedianBisectAndRead` uses at most `2 * act.card` queries, produces two set-theoretically
disjoint valid sub-cells partitioning `C` with exact active reader evaluations, and contracts
the total scaled active reader mass on **both** children to at most `(3 / 4)` of the parent's. -/
theorem spec_weightedMedianBisectAndRead {n k : ℕ}
    (V : Fin n → CakeValuation)
    (buyers : Fin k → Fin n) (rowScale : Fin k → ℝ)
    (hscale_nn : ∀ i : Fin k, 0 ≤ rowScale i)
    (act : Finset (Fin k)) (C : ChartCell) (hC : C.Valid)
    (w_raw : Fin k → ℝ)
    (hw_raw : ∀ i ∈ act, w_raw i = (V (buyers i)).val C.toSet) :
    RWTree.Spec V
      (fun res =>
        let x_med := res.1
        let childL := res.2.1
        let childR := res.2.2.1
        let wL := res.2.2.2.1
        let wR := res.2.2.2.2
        C.a ≤ x_med ∧ x_med ≤ C.b ∧
        childL = C.splitLeft x_med ∧ childR = C.splitRight x_med ∧
        childL.Valid ∧ childR.Valid ∧
        Disjoint childL.toSet childR.toSet ∧
        childL.toSet ∪ childR.toSet = C.toSet ∧
        (∀ i ∈ act, wL i = (V (buyers i)).val childL.toSet) ∧
        (∀ i ∈ act, wR i = (V (buyers i)).val childR.toSet) ∧
        (∑ i ∈ act, rowScale i * (V (buyers i)).val childL.toSet ≤
          (3 / 4 : ℝ) * ∑ i ∈ act, rowScale i * w_raw i) ∧
        (∑ i ∈ act, rowScale i * (V (buyers i)).val childR.toSet ≤
          (3 / 4 : ℝ) * ∑ i ∈ act, rowScale i * w_raw i))
      (2 * act.card)
      (weightedMedianBisectAndRead buyers rowScale act C w_raw) := by
  let w_scaled : Fin k → ℝ := fun i => rowScale i * w_raw i
  have hw_scaled_nn : ∀ i ∈ act, 0 ≤ w_scaled i := by
    intro i hi
    dsimp [w_scaled]
    rw [hw_raw i hi]
    exact mul_nonneg (hscale_nn i) ((V (buyers i)).val_nonneg _)
  let posAct : Finset (Fin k) :=
    @Finset.filter (Fin k) (fun i => 0 < w_scaled i) (Classical.decPred _) act
  have hmem_pos : ∀ {i}, i ∈ posAct ↔ i ∈ act ∧ 0 < w_scaled i :=
    fun {i} => @Finset.mem_filter (Fin k) (fun i => 0 < w_scaled i) (Classical.decPred _) act i
  have hpos_sub : posAct ⊆ act := fun _ h => (hmem_pos.mp h).1
  unfold weightedMedianBisectAndRead
  by_cases hpos : posAct.Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true hpos)]
    have hcut_spec : ∀ i ∈ posAct,
        RWTree.Spec V
          (fun b => C.a ≤ b ∧ b ≤ C.b ∧ (V (buyers i)).val (Set.Icc C.a b) = w_raw i / 2)
          1 (RWTree.askCut (buyers i) C.a (w_raw i / 2)) := by
      intro i hi
      rcases hmem_pos.mp hi with ⟨hi_act, hwi_pos⟩
      have hw_eq : w_raw i = (V (buyers i)).val (Set.Icc C.a C.b) := by
        rw [hw_raw i hi_act, ChartCell.val_eq_Icc _ _ hC.2.1]
      have hw_raw_pos : 0 < w_raw i := by
        by_contra hnot
        push Not at hnot
        have : w_scaled i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hscale_nn i) hnot
        linarith
      have ha0 : 0 ≤ C.a := hC.1
      have ha1 : C.a ≤ 1 := le_trans hC.2.1 hC.2.2
      have ht0 : 0 ≤ w_raw i / 2 := by linarith
      have ht1 : w_raw i / 2 ≤ (V (buyers i)).val (Set.Icc C.a 1) := by
        have hsub : Set.Icc C.a C.b ⊆ Set.Icc C.a 1 :=
          Set.Icc_subset_Icc_right hC.2.2
        have hle := (V (buyers i)).val_mono hsub
        linarith [hw_eq]
      refine (RWTree.Spec.askCut (buyers i) ha0 ha1 ht0 ht1).mono_post ?_
      rintro b ⟨hab, _, hval⟩
      have hxb : b ≤ C.b := by
        by_contra hgt
        push Not at hgt
        have hsub : Set.Icc C.a C.b ⊆ Set.Icc C.a b :=
          Set.Icc_subset_Icc_right hgt.le
        have hle := (V (buyers i)).val_mono hsub
        linarith [hw_eq, hval, hw_raw_pos]
      exact ⟨hab, hxb, hval⟩
    have hbatch_cut := spec_runOnFinset posAct (fun _ => C.a)
      (fun i => RWTree.askCut (buyers i) C.a (w_raw i / 2))
      (fun i b => C.a ≤ b ∧ b ≤ C.b ∧ (V (buyers i)).val (Set.Icc C.a b) = w_raw i / 2)
      1 hcut_spec
    have hbudget : 1 * posAct.card + 1 * act.card ≤ 2 * act.card := by
      have := Finset.card_le_card hpos_sub
      omega
    refine (RWTree.Spec.bind hbatch_cut fun marks hmarks => ?_).mono_budget hbudget
    rcases hmarks with ⟨hmarks_in, _⟩
    set j_med := pickWeightedMedianIdx posAct hpos w_scaled marks
    have hmed_spec := pickWeightedMedianIdx_spec posAct hpos w_scaled
      (fun i hi => hw_scaled_nn i (hpos_sub hi)) marks
    rcases hmed_spec with ⟨hj_med_pos, hLe_half, hGe_half⟩
    have hj_bounds := hmarks_in j_med hj_med_pos
    set x_med := min C.b (max C.a (marks j_med))
    have hx_med_eq : x_med = marks j_med := by
      dsimp [x_med]
      rw [max_eq_right hj_bounds.1, min_eq_right hj_bounds.2.1]
    have hax_med : C.a ≤ x_med := by linarith [hj_bounds.1, hx_med_eq]
    have hxb_med : x_med ≤ C.b := by linarith [hj_bounds.2.1, hx_med_eq]
    have heval_spec : ∀ i ∈ act,
        RWTree.Spec V (fun r => r = (V (buyers i)).val (Set.Icc C.a x_med)) 1
          (RWTree.askEval (buyers i) C.a x_med) :=
      fun i _ => RWTree.Spec.askEval (buyers i) hC.1 hax_med (le_trans hxb_med hC.2.2)
    have hbatch_eval := spec_runOnFinset act (fun _ => 0)
      (fun i => RWTree.askEval (buyers i) C.a x_med)
      (fun i r => r = (V (buyers i)).val (Set.Icc C.a x_med))
      1 heval_spec
    dsimp [RWTree.map]
    refine (hbatch_eval.bind (q₂ := 0) fun evals hevals => .pure ?_).mono_budget (by omega)
    rcases hevals with ⟨hevals_in, _⟩
    let childL := C.splitLeft x_med
    let childR := C.splitRight x_med
    have hL_val : childL.Valid := hC.splitLeft hax_med hxb_med
    have hR_val : childR.Valid := hC.splitRight hax_med hxb_med
    have hwL_eq : ∀ i ∈ act, evals i = (V (buyers i)).val childL.toSet := by
      intro i hi
      rw [hevals_in i hi, ← ChartCell.val_splitLeft_eq_Icc _ C hax_med]
    have hwR_eq : ∀ i ∈ act,
        (if i ∈ act then w_raw i - evals i else 0) = (V (buyers i)).val childR.toSet := by
      intro i hi
      simp only [hi, ↓reduceIte, hw_raw i hi, hwL_eq i hi]
      have hadd := ChartCell.val_split_add (V (buyers i)) hC hax_med hxb_med
      linarith
    -- Verify the 3/4 contraction on both children!
    have hpos_sum : ∑ i ∈ posAct, w_scaled i = ∑ i ∈ act, w_scaled i := by
      refine Finset.sum_subset hpos_sub fun i hi hnot => ?_
      have hnot_pos : ¬ (0 < w_scaled i) := fun hp => hnot (hmem_pos.mpr ⟨hi, hp⟩)
      linarith [hw_scaled_nn i hi]
    have hzero_outside : ∀ i ∈ act, i ∉ posAct →
        rowScale i * (V (buyers i)).val childL.toSet = 0 ∧
        rowScale i * (V (buyers i)).val childR.toSet = 0 := by
      intro i hi hnot
      have hnot_pos : ¬ (0 < w_scaled i) := fun hp => hnot (hmem_pos.mpr ⟨hi, hp⟩)
      have hw0 : w_scaled i = 0 := le_antisymm (le_of_not_gt hnot_pos) (hw_scaled_nn i hi)
      have hadd := ChartCell.val_split_add (V (buyers i)) hC hax_med hxb_med
      have hnnL : 0 ≤ rowScale i * (V (buyers i)).val childL.toSet :=
        mul_nonneg (hscale_nn i) ((V (buyers i)).val_nonneg _)
      have hnnR : 0 ≤ rowScale i * (V (buyers i)).val childR.toSet :=
        mul_nonneg (hscale_nn i) ((V (buyers i)).val_nonneg _)
      have hsum0 : rowScale i * (V (buyers i)).val childL.toSet +
          rowScale i * (V (buyers i)).val childR.toSet = 0 := by
        rw [← mul_add, hadd, ← hw_raw i hi]
        exact hw0
      exact ⟨by linarith, by linarith⟩
    -- Left child 3/4 bound
    have hL_bound : ∑ i ∈ act, rowScale i * (V (buyers i)).val childL.toSet ≤
        (3 / 4 : ℝ) * ∑ i ∈ act, w_scaled i := by
      rw [← Finset.sum_subset hpos_sub (fun i hi hnot => (hzero_outside i hi hnot).1), ← hpos_sum]
      let GeSet := @Finset.filter (Fin k) (fun i => marks j_med ≤ marks i)
        (Classical.decPred _) posAct
      let LtSet := @Finset.filter (Fin k) (fun i => marks i < marks j_med)
        (Classical.decPred _) posAct
      have hmGe : ∀ {i}, i ∈ GeSet ↔ i ∈ posAct ∧ marks j_med ≤ marks i :=
        fun {i} => @Finset.mem_filter (Fin k) _ (Classical.decPred _) posAct i
      have hmLt : ∀ {i}, i ∈ LtSet ↔ i ∈ posAct ∧ marks i < marks j_med :=
        fun {i} => @Finset.mem_filter (Fin k) _ (Classical.decPred _) posAct i
      have hdisj : Disjoint GeSet LtSet := by
        rw [Finset.disjoint_left]
        intro i h1 h2; linarith [(hmGe.mp h1).2, (hmLt.mp h2).2]
      have hunion : GeSet ∪ LtSet = posAct := by
        ext i; simp only [Finset.mem_union, hmGe, hmLt]
        exact ⟨fun h => h.elim And.left And.left,
          fun hi => (le_or_gt (marks j_med) (marks i)).imp (fun h => ⟨hi, h⟩) (fun h => ⟨hi, h⟩)⟩
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_union hdisj]
      have hGe_le : ∑ i ∈ GeSet, rowScale i * (V (buyers i)).val childL.toSet ≤
          ∑ i ∈ GeSet, (w_scaled i / 2) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rcases hmGe.mp hi with ⟨hip, hmi⟩
        have hcut_i := hmarks_in i hip
        rw [ChartCell.val_splitLeft_eq_Icc _ C hax_med]
        have hmi' : x_med ≤ marks i := by linarith [hx_med_eq]
        have hsub : Set.Icc C.a x_med ⊆ Set.Icc C.a (marks i) :=
          Set.Icc_subset_Icc_right hmi'
        have hval_le : (V (buyers i)).val (Set.Icc C.a x_med) ≤ w_raw i / 2 := by
          rw [← hcut_i.2.2]
          exact (V (buyers i)).val_mono hsub
        dsimp [w_scaled]
        have := mul_le_mul_of_nonneg_left hval_le (hscale_nn i)
        linarith
      have hLt_le : ∑ i ∈ LtSet, rowScale i * (V (buyers i)).val childL.toSet ≤
          ∑ i ∈ LtSet, w_scaled i := by
        refine Finset.sum_le_sum fun i hi => ?_
        rcases hmLt.mp hi with ⟨hip, _⟩
        have hi_act := hpos_sub hip
        have hadd := ChartCell.val_split_add (V (buyers i)) hC hax_med hxb_med
        have hnnR := (V (buyers i)).val_nonneg childR.toSet
        have hval_le : (V (buyers i)).val childL.toSet ≤ w_raw i := by
          rw [hw_raw i hi_act]; linarith
        exact mul_le_mul_of_nonneg_left hval_le (hscale_nn i)
      rw [← Finset.sum_div] at hGe_le
      have hGe_half' : ((∑ i ∈ GeSet, w_scaled i) + (∑ i ∈ LtSet, w_scaled i)) / 2 ≤
          ∑ i ∈ GeSet, w_scaled i := by
        rwa [← Finset.sum_union hdisj, hunion]
      linarith
    -- Right child 3/4 bound
    have hR_bound : ∑ i ∈ act, rowScale i * (V (buyers i)).val childR.toSet ≤
        (3 / 4 : ℝ) * ∑ i ∈ act, w_scaled i := by
      rw [← Finset.sum_subset hpos_sub (fun i hi hnot => (hzero_outside i hi hnot).2), ← hpos_sum]
      let LeSet := @Finset.filter (Fin k) (fun i => marks i ≤ marks j_med)
        (Classical.decPred _) posAct
      let GtSet := @Finset.filter (Fin k) (fun i => marks j_med < marks i)
        (Classical.decPred _) posAct
      have hmLe : ∀ {i}, i ∈ LeSet ↔ i ∈ posAct ∧ marks i ≤ marks j_med :=
        fun {i} => @Finset.mem_filter (Fin k) _ (Classical.decPred _) posAct i
      have hmGt : ∀ {i}, i ∈ GtSet ↔ i ∈ posAct ∧ marks j_med < marks i :=
        fun {i} => @Finset.mem_filter (Fin k) _ (Classical.decPred _) posAct i
      have hdisj : Disjoint LeSet GtSet := by
        rw [Finset.disjoint_left]
        intro i h1 h2; linarith [(hmLe.mp h1).2, (hmGt.mp h2).2]
      have hunion : LeSet ∪ GtSet = posAct := by
        ext i; simp only [Finset.mem_union, hmLe, hmGt]
        exact ⟨fun h => h.elim And.left And.left,
          fun hi => (le_or_gt (marks i) (marks j_med)).imp (fun h => ⟨hi, h⟩) (fun h => ⟨hi, h⟩)⟩
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_union hdisj]
      have hLe_le : ∑ i ∈ LeSet, rowScale i * (V (buyers i)).val childR.toSet ≤
          ∑ i ∈ LeSet, (w_scaled i / 2) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rcases hmLe.mp hi with ⟨hip, hmi⟩
        have hi_act := hpos_sub hip
        have hcut_i := hmarks_in i hip
        rw [ChartCell.val_splitRight_eq_Icc _ C hxb_med]
        have hmi' : marks i ≤ x_med := by linarith [hx_med_eq]
        have hsub : Set.Icc x_med C.b ⊆ Set.Icc (marks i) C.b :=
          Set.Icc_subset_Icc_left hmi'
        have hright_half : (V (buyers i)).val (Set.Icc (marks i) C.b) = w_raw i / 2 := by
          have hadd_i := ChartCell.val_split_add (V (buyers i)) hC hcut_i.1 hcut_i.2.1
          rw [ChartCell.val_splitLeft_eq_Icc _ C hcut_i.1,
              ChartCell.val_splitRight_eq_Icc _ C hcut_i.2.1,
              ← hw_raw i hi_act, hcut_i.2.2] at hadd_i
          linarith
        have hval_le : (V (buyers i)).val (Set.Icc x_med C.b) ≤ w_raw i / 2 := by
          rw [← hright_half]
          exact (V (buyers i)).val_mono hsub
        dsimp [w_scaled]
        have := mul_le_mul_of_nonneg_left hval_le (hscale_nn i)
        linarith
      have hGt_le : ∑ i ∈ GtSet, rowScale i * (V (buyers i)).val childR.toSet ≤
          ∑ i ∈ GtSet, w_scaled i := by
        refine Finset.sum_le_sum fun i hi => ?_
        rcases hmGt.mp hi with ⟨hip, _⟩
        have hi_act := hpos_sub hip
        have hadd := ChartCell.val_split_add (V (buyers i)) hC hax_med hxb_med
        have hnnL := (V (buyers i)).val_nonneg childL.toSet
        have hval_le : (V (buyers i)).val childR.toSet ≤ w_raw i := by
          rw [hw_raw i hi_act]; linarith
        exact mul_le_mul_of_nonneg_left hval_le (hscale_nn i)
      rw [← Finset.sum_div] at hLe_le
      have hLe_half' : ((∑ i ∈ LeSet, w_scaled i) + (∑ i ∈ GtSet, w_scaled i)) / 2 ≤
          ∑ i ∈ LeSet, w_scaled i := by
        rwa [← Finset.sum_union hdisj, hunion]
      linarith
    exact ⟨hax_med, hxb_med, rfl, rfl, hL_val, hR_val, C.disjoint_split x_med,
      C.split_union_eq hax_med hxb_med, hwL_eq, hwR_eq, hL_bound, hR_bound⟩
  · rw [dite_eq_right_of_eq_false (eq_false hpos)]
    refine .pure ?_
    have hW_zero : ∑ i ∈ act, w_scaled i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hnot_pos : ¬ (0 < w_scaled i) :=
        fun hp => hpos ⟨i, hmem_pos.mpr ⟨hi, hp⟩⟩
      linarith [hw_scaled_nn i hi]
    have hL_empty : (C.splitLeft C.a).toSet = ∅ := by
      simp [ChartCell.splitLeft, ChartCell.toSet]
    have hR_eq : (C.splitRight C.a).toSet = C.toSet := by
      rw [ChartCell.splitRight_self_a]
    refine ⟨le_rfl, hC.2.1, rfl, rfl, hC.splitLeft le_rfl hC.2.1, hC.splitRight le_rfl hC.2.1,
      C.disjoint_split C.a, C.split_union_eq le_rfl hC.2.1, ?_, ?_, ?_, ?_⟩
    · intro i _; simp [hL_empty]
    · intro i hi; dsimp; rw [hR_eq, hw_raw i hi]
    · simp only [hL_empty, CakeValuation.val_empty, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg hw_scaled_nn)
    · simp only [hR_eq]
      have hsum_eq : ∑ i ∈ act, rowScale i * (V (buyers i)).val C.toSet =
          ∑ i ∈ act, w_scaled i :=
        Finset.sum_congr rfl fun i hi => by dsimp [w_scaled]; rw [hw_raw i hi]
      rw [hsum_eq, hW_zero]
      norm_num

/-- Weighted-median cut-only step (`≤ act.card` cut queries): asks each positive active reader
`i ∈ act` for `RWTree.askCut i C.a (w i / 2)` and returns `(x_med, childL, childR)`. -/
noncomputable def weightedMedianCutOnly {n : ℕ}
    (act : Finset (Fin n)) (C : ChartCell) (w : Fin n → ℝ) :
    RWTree n (ℝ × ChartCell × ChartCell) :=
  let posAct : Finset (Fin n) :=
    @Finset.filter (Fin n) (fun i => 0 < w i) (Classical.decPred _) act
  if hpos : posAct.Nonempty then
    (runOnFinset posAct (fun _ => C.a)
      (fun i => RWTree.askCut i C.a (w i / 2))).map fun marks =>
      let j_med := pickWeightedMedianIdx posAct hpos w marks
      let x_med := min C.b (max C.a (marks j_med))
      (x_med, C.splitLeft x_med, C.splitRight x_med)
  else
    .pure (C.a, C.splitLeft C.a, C.splitRight C.a)

/-- **Weighted-Median Bisection (`≤ act.card` queries)** (Appendix A.4, p. 26, lines 1368–1372):
Asking each `i ∈ act` with `w i > 0` for `RWTree.askCut i C.a (w i / 2)` (`≤ act.card` queries)
and splitting `C` at the weighted median `x_med ∈ [C.a, C.b]` produces two disjoint valid
children whose active reader masses are **both at most `(3 / 4) * ∑_{i ∈ act} w i`**, valid for
every legal cut reply on zero-value plateaus. -/
theorem weighted_median_bisection {n : ℕ}
    (V : Fin n → CakeValuation)
    (act : Finset (Fin n)) (C : ChartCell) (hC : C.Valid)
    (w : Fin n → ℝ) (hw : ∀ i ∈ act, w i = (V i).val (Set.Icc C.a C.b)) :
    RWTree.Spec V
      (fun res =>
        let x_med := res.1
        let childL := res.2.1
        let childR := res.2.2
        C.a ≤ x_med ∧ x_med ≤ C.b ∧
        childL = C.splitLeft x_med ∧ childR = C.splitRight x_med ∧
        childL.Valid ∧ childR.Valid ∧
        Disjoint childL.toSet childR.toSet ∧
        childL.toSet ∪ childR.toSet = C.toSet ∧
        (∑ i ∈ act, (V i).val childL.toSet ≤ (3 / 4 : ℝ) * ∑ i ∈ act, w i) ∧
        (∑ i ∈ act, (V i).val childR.toSet ≤ (3 / 4 : ℝ) * ∑ i ∈ act, w i))
      act.card
      (weightedMedianCutOnly act C w) := by
  have hw_nn : ∀ i ∈ act, 0 ≤ w i := fun i hi => by
    rw [hw i hi]; exact (V i).val_nonneg _
  let posAct : Finset (Fin n) :=
    @Finset.filter (Fin n) (fun i => 0 < w i) (Classical.decPred _) act
  have hmem_pos : ∀ {i}, i ∈ posAct ↔ i ∈ act ∧ 0 < w i :=
    fun {i} => @Finset.mem_filter (Fin n) (fun i => 0 < w i) (Classical.decPred _) act i
  have hpos_sub : posAct ⊆ act := fun _ h => (hmem_pos.mp h).1
  unfold weightedMedianCutOnly
  by_cases hpos : posAct.Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true hpos)]
    have hcut_spec : ∀ i ∈ posAct,
        RWTree.Spec V
          (fun b => C.a ≤ b ∧ b ≤ C.b ∧ (V i).val (Set.Icc C.a b) = w i / 2)
          1 (RWTree.askCut i C.a (w i / 2)) := by
      intro i hi
      rcases hmem_pos.mp hi with ⟨hi_act, hwi_pos⟩
      have ht1 : w i / 2 ≤ (V i).val (Set.Icc C.a 1) := by
        have hsub : Set.Icc C.a C.b ⊆ Set.Icc C.a 1 := Set.Icc_subset_Icc_right hC.2.2
        have hle := (V i).val_mono hsub
        linarith [hw i hi_act]
      refine (RWTree.Spec.askCut i hC.1 (le_trans hC.2.1 hC.2.2) (by linarith) ht1).mono_post ?_
      rintro b ⟨hab, _, hval⟩
      have hxb : b ≤ C.b := by
        by_contra hgt
        push Not at hgt
        have hsub : Set.Icc C.a C.b ⊆ Set.Icc C.a b := Set.Icc_subset_Icc_right hgt.le
        have hle := (V i).val_mono hsub
        linarith [hw i hi_act, hval, hwi_pos]
      exact ⟨hab, hxb, hval⟩
    have hbatch := spec_runOnFinset posAct (fun _ => C.a)
      (fun i => RWTree.askCut i C.a (w i / 2))
      (fun i b => C.a ≤ b ∧ b ≤ C.b ∧ (V i).val (Set.Icc C.a b) = w i / 2)
      1 hcut_spec
    dsimp [RWTree.map]
    have hbud : 1 * posAct.card + 0 ≤ act.card := by
      have := Finset.card_le_card hpos_sub
      omega
    refine (hbatch.bind (q₂ := 0) fun marks hmarks => .pure ?_).mono_budget hbud
    rcases hmarks with ⟨hmarks_in, _⟩
    set j_med := pickWeightedMedianIdx posAct hpos w marks
    rcases pickWeightedMedianIdx_spec posAct hpos w
      (fun i hi => hw_nn i (hpos_sub hi)) marks with ⟨hj_pos, hLe_half, hGe_half⟩
    have hj_b := hmarks_in j_med hj_pos
    set x_med := min C.b (max C.a (marks j_med))
    have hx_eq : x_med = marks j_med := by
      dsimp [x_med]; rw [max_eq_right hj_b.1, min_eq_right hj_b.2.1]
    have hax : C.a ≤ x_med := by linarith [hj_b.1, hx_eq]
    have hxb : x_med ≤ C.b := by linarith [hj_b.2.1, hx_eq]
    let childL := C.splitLeft x_med
    let childR := C.splitRight x_med
    have hpos_sum : ∑ i ∈ posAct, w i = ∑ i ∈ act, w i := by
      refine Finset.sum_subset hpos_sub fun i hi hnot => ?_
      have : ¬ (0 < w i) := fun hp => hnot (hmem_pos.mpr ⟨hi, hp⟩)
      linarith [hw_nn i hi]
    have hzero_out : ∀ i ∈ act, i ∉ posAct →
        (V i).val childL.toSet = 0 ∧ (V i).val childR.toSet = 0 := by
      intro i hi hnot
      have : ¬ (0 < w i) := fun hp => hnot (hmem_pos.mpr ⟨hi, hp⟩)
      have hw0 : w i = 0 := le_antisymm (le_of_not_gt this) (hw_nn i hi)
      have hadd := ChartCell.val_split_add (V i) hC hax hxb
      rw [ChartCell.val_eq_Icc _ C hC.2.1, ← hw i hi, hw0] at hadd
      exact ⟨by linarith [(V i).val_nonneg childL.toSet, (V i).val_nonneg childR.toSet],
             by linarith [(V i).val_nonneg childL.toSet, (V i).val_nonneg childR.toSet]⟩
    have hL_le : ∑ i ∈ act, (V i).val childL.toSet ≤ (3 / 4 : ℝ) * ∑ i ∈ act, w i := by
      rw [← Finset.sum_subset hpos_sub (fun i hi hnot => (hzero_out i hi hnot).1), ← hpos_sum]
      let GeSet := @Finset.filter (Fin n) (fun i => marks j_med ≤ marks i) (Classical.decPred _) posAct
      let LtSet := @Finset.filter (Fin n) (fun i => marks i < marks j_med) (Classical.decPred _) posAct
      have hmGe : ∀ {i}, i ∈ GeSet ↔ i ∈ posAct ∧ marks j_med ≤ marks i :=
        fun {i} => @Finset.mem_filter (Fin n) _ (Classical.decPred _) posAct i
      have hmLt : ∀ {i}, i ∈ LtSet ↔ i ∈ posAct ∧ marks i < marks j_med :=
        fun {i} => @Finset.mem_filter (Fin n) _ (Classical.decPred _) posAct i
      have hdisj : Disjoint GeSet LtSet := by
        rw [Finset.disjoint_left]; intro i h1 h2; linarith [(hmGe.mp h1).2, (hmLt.mp h2).2]
      have hunion : GeSet ∪ LtSet = posAct := by
        ext i; simp only [Finset.mem_union, hmGe, hmLt]
        exact ⟨fun h => h.elim And.left And.left,
          fun hi => (le_or_gt (marks j_med) (marks i)).imp (fun h => ⟨hi, h⟩) (fun h => ⟨hi, h⟩)⟩
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_union hdisj]
      have h1 : ∑ i ∈ GeSet, (V i).val childL.toSet ≤ (∑ i ∈ GeSet, w i) / 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun i hi => ?_
        rcases hmGe.mp hi with ⟨hip, hmi⟩
        have hmi' : x_med ≤ marks i := by linarith [hx_eq]
        have hsub : Set.Icc C.a x_med ⊆ Set.Icc C.a (marks i) := Set.Icc_subset_Icc_right hmi'
        rw [ChartCell.val_splitLeft_eq_Icc _ C hax, ← (hmarks_in i hip).2.2]
        exact (V i).val_mono hsub
      have h2 : ∑ i ∈ LtSet, (V i).val childL.toSet ≤ ∑ i ∈ LtSet, w i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_act := hpos_sub (hmLt.mp hi).1
        have hsub : Set.Icc C.a x_med ⊆ Set.Icc C.a C.b := Set.Icc_subset_Icc_right hxb
        rw [ChartCell.val_splitLeft_eq_Icc _ C hax, hw i hi_act]
        exact (V i).val_mono hsub
      have hGe' : ((∑ i ∈ GeSet, w i) + (∑ i ∈ LtSet, w i)) / 2 ≤ ∑ i ∈ GeSet, w i := by
        rwa [← Finset.sum_union hdisj, hunion]
      linarith
    have hR_le : ∑ i ∈ act, (V i).val childR.toSet ≤ (3 / 4 : ℝ) * ∑ i ∈ act, w i := by
      rw [← Finset.sum_subset hpos_sub (fun i hi hnot => (hzero_out i hi hnot).2), ← hpos_sum]
      let LeSet := @Finset.filter (Fin n) (fun i => marks i ≤ marks j_med) (Classical.decPred _) posAct
      let GtSet := @Finset.filter (Fin n) (fun i => marks j_med < marks i) (Classical.decPred _) posAct
      have hmLe : ∀ {i}, i ∈ LeSet ↔ i ∈ posAct ∧ marks i ≤ marks j_med :=
        fun {i} => @Finset.mem_filter (Fin n) _ (Classical.decPred _) posAct i
      have hmGt : ∀ {i}, i ∈ GtSet ↔ i ∈ posAct ∧ marks j_med < marks i :=
        fun {i} => @Finset.mem_filter (Fin n) _ (Classical.decPred _) posAct i
      have hdisj : Disjoint LeSet GtSet := by
        rw [Finset.disjoint_left]; intro i h1 h2; linarith [(hmLe.mp h1).2, (hmGt.mp h2).2]
      have hunion : LeSet ∪ GtSet = posAct := by
        ext i; simp only [Finset.mem_union, hmLe, hmGt]
        exact ⟨fun h => h.elim And.left And.left,
          fun hi => (le_or_gt (marks i) (marks j_med)).imp (fun h => ⟨hi, h⟩) (fun h => ⟨hi, h⟩)⟩
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_union hdisj]
      have h1 : ∑ i ∈ LeSet, (V i).val childR.toSet ≤ (∑ i ∈ LeSet, w i) / 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun i hi => ?_
        rcases hmLe.mp hi with ⟨hip, hmi⟩
        have hi_act := hpos_sub hip
        have hcut_i := hmarks_in i hip
        rw [ChartCell.val_splitRight_eq_Icc _ C hxb]
        have hright_half : (V i).val (Set.Icc (marks i) C.b) = w i / 2 := by
          have hadd_i := ChartCell.val_split_add (V i) hC hcut_i.1 hcut_i.2.1
          rw [ChartCell.val_splitLeft_eq_Icc _ C hcut_i.1,
              ChartCell.val_splitRight_eq_Icc _ C hcut_i.2.1,
              ChartCell.val_eq_Icc _ C hC.2.1, ← hw i hi_act, hcut_i.2.2] at hadd_i
          linarith
        have hmi' : marks i ≤ x_med := by linarith [hx_eq]
        have hsub : Set.Icc x_med C.b ⊆ Set.Icc (marks i) C.b := Set.Icc_subset_Icc_left hmi'
        rw [← hright_half]
        exact (V i).val_mono hsub
      have h2 : ∑ i ∈ GtSet, (V i).val childR.toSet ≤ ∑ i ∈ GtSet, w i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_act := hpos_sub (hmGt.mp hi).1
        have hsub : Set.Icc x_med C.b ⊆ Set.Icc C.a C.b := Set.Icc_subset_Icc_left hax
        rw [ChartCell.val_splitRight_eq_Icc _ C hxb, hw i hi_act]
        exact (V i).val_mono hsub
      have hLe' : ((∑ i ∈ LeSet, w i) + (∑ i ∈ GtSet, w i)) / 2 ≤ ∑ i ∈ LeSet, w i := by
        rwa [← Finset.sum_union hdisj, hunion]
      linarith
    exact ⟨hax, hxb, rfl, rfl, hC.splitLeft hax hxb, hC.splitRight hax hxb,
      C.disjoint_split x_med, C.split_union_eq hax hxb, hL_le, hR_le⟩
  · rw [dite_eq_right_of_eq_false (eq_false hpos)]
    refine .pure ?_
    have hW0 : ∑ i ∈ act, w i = 0 := Finset.sum_eq_zero fun i hi =>
      le_antisymm (le_of_not_gt fun hp => hpos ⟨i, hmem_pos.mpr ⟨hi, hp⟩⟩) (hw_nn i hi)
    have hL0 : (C.splitLeft C.a).toSet = ∅ := by simp [ChartCell.splitLeft, ChartCell.toSet]
    have hR0 : (C.splitRight C.a).toSet = C.toSet := by rw [ChartCell.splitRight_self_a]
    refine ⟨le_rfl, hC.2.1, rfl, rfl, hC.splitLeft le_rfl hC.2.1, hC.splitRight le_rfl hC.2.1,
      C.disjoint_split C.a, C.split_union_eq le_rfl hC.2.1, ?_, ?_⟩
    · simp [hL0, hW0]
    · simp only [hR0]
      have hseq : ∑ i ∈ act, (V i).val C.toSet = ∑ i ∈ act, w i :=
        Finset.sum_congr rfl fun i hi => by rw [hw i hi, ChartCell.val_eq_Icc _ C hC.2.1]
      rw [hseq, hW0]
      norm_num

end SparsificationAndMedian

/-! ## Part 3: Recorded Charts, Moment Integrals, and Lemma A.5 (General Bound) -/

section MomentRoundingCore

/-- Input specification for **Lemma A.5 (`Preserving finitely many moments`)** (lines 1311–1319):
* `k` participating measures mapped to buyers via `buyers : Fin k → Fin n`, with nonnegative scale
  factors `rowScale : Fin k → ℝ` (supporting normalization on a larger chart as well as zero
  restrictions `rowScale i = 0`; set `rowScale = fun _ => 1` for unscaled measures of mass `≤ 1`).
* `M₀` pairwise disjoint valid recorded chart cells `cells : Fin M₀ → ChartCell` (the common cells
  of all color step rates and moment step weights).
* Nonnegative step rates `rate₀ : Fin M₀ → Color → ℝ` summing to `1` on each cell.
* `D ≥ 1` prescribed moments, where moment `r` integrates color `momentColor r` times step weight
  `weightVal r ∈ [0, 1]` against measure `momentReader r`.
* Pre-existing public readings `initVal : Fin k → Fin M₀ → ℝ` of every input cell in all `k`
  participating measures. -/
structure RecordedMomentProblem (n k M₀ D : ℕ) (Color : Type) [Fintype Color] where
  buyers : Fin k → Fin n
  rowScale : Fin k → ℝ
  hscale_nn : ∀ i : Fin k, 0 ≤ rowScale i
  cells : Fin M₀ → ChartCell
  hcells_valid : ∀ A : Fin M₀, (cells A).Valid
  hcells_disj : Pairwise (fun A B : Fin M₀ => Disjoint (cells A).toSet (cells B).toSet)
  rate₀ : Fin M₀ → Color → ℝ
  hrate_nn : ∀ (A : Fin M₀) (c : Color), 0 ≤ rate₀ A c
  hrate_sum : ∀ A : Fin M₀, ∑ c : Color, rate₀ A c = 1
  hD_pos : 1 ≤ D
  momentColor : Fin D → Color
  momentReader : Fin D → Fin k
  weightVal : Fin D → Fin M₀ → ℝ
  hweight_mem : ∀ (r : Fin D) (A : Fin M₀), weightVal r A ∈ Set.Icc (0 : ℝ) 1
  initVal : Fin k → Fin M₀ → ℝ

/-- A single color-assigned sub-cell in the rounded output chart. -/
structure OutputAtom (M₀ : ℕ) (Color : Type) where
  cell : ChartCell
  origIdx : Fin M₀
  color : Color

/-- Output of the Robertson–Webb moment-rounding subroutines for Lemma A.5:
disjoint output atoms partitioning the chart, their public readings in all `k` measures, the set
of newly created public boundaries, and their public prefix readings `[0, x]` in all `k` measures. -/
structure MomentRoundingResult (k M₀ : ℕ) (Color : Type) where
  atoms : List (OutputAtom M₀ Color)
  atomVal : Fin atoms.length → Fin k → ℝ
  newBoundaries : Finset ℝ
  boundaryPrefixVal : ℝ → Fin k → ℝ

namespace MomentRoundingResult

/-- The physical cake piece `Y_c ⊆ [0, 1]` assigned to color `c`. -/
def piece {k M₀ : ℕ} {Color : Type} [DecidableEq Color]
    (res : MomentRoundingResult k M₀ Color) (c : Color) : Set ℝ :=
  ⋃ a ∈ res.atoms.filter (fun a => a.color = c), a.cell.toSet

end MomentRoundingResult

namespace RecordedMomentProblem

variable {n k M₀ D : ℕ} {Color : Type} [Fintype Color]

/-- Underlying subset `C = ⋃ A, (cells A).toSet ⊆ [0, 1]` of the input chart. -/
def chartSet (inp : RecordedMomentProblem n k M₀ D Color) : Set ℝ :=
  ⋃ A : Fin M₀, (inp.cells A).toSet

/-- Set of pre-existing boundary points of the input cells. -/
noncomputable def origEndpoints (inp : RecordedMomentProblem n k M₀ D Color) : Finset ℝ :=
  letI := Classical.decEq ℝ
  (Finset.univ : Finset (Fin M₀)).biUnion (fun A => {(inp.cells A).a, (inp.cells A).b})

lemma mem_origEndpoints_a (inp : RecordedMomentProblem n k M₀ D Color) (A : Fin M₀) :
    (inp.cells A).a ∈ inp.origEndpoints := by
  classical
  unfold origEndpoints
  refine Finset.mem_biUnion.mpr ⟨A, Finset.mem_univ A, ?_⟩
  simp

lemma mem_origEndpoints_b (inp : RecordedMomentProblem n k M₀ D Color) (A : Fin M₀) :
    (inp.cells A).b ∈ inp.origEndpoints := by
  classical
  unfold origEndpoints
  refine Finset.mem_biUnion.mpr ⟨A, Finset.mem_univ A, ?_⟩
  simp

/-- Default color extracted from `D ≥ 1` (`momentColor 0`). -/
def defaultColor (inp : RecordedMomentProblem n k M₀ D Color) : Color :=
  inp.momentColor ⟨0, inp.hD_pos⟩

/-- Since `D ≥ 1` and `momentReader : Fin D → Fin k`, we automatically have `1 ≤ k`. -/
lemma k_pos (inp : RecordedMomentProblem n k M₀ D Color) : 1 ≤ k := by
  have := (inp.momentReader ⟨0, inp.hD_pos⟩).isLt
  omega

lemma isCakeBundle_chartSet (inp : RecordedMomentProblem n k M₀ D Color) :
    IsCakeBundle inp.chartSet := by
  refine ⟨(List.finRange M₀).map (fun A => (inp.cells A).toSet), ?_, ?_⟩
  · intro I hI
    rcases List.mem_map.mp hI with ⟨A, _, rfl⟩
    exact (inp.hcells_valid A).isCakeInterval
  · ext x
    simp [chartSet, List.mem_finRange]

lemma measurableSet_chartSet (inp : RecordedMomentProblem n k M₀ D Color) :
    MeasurableSet inp.chartSet :=
  inp.isCakeBundle_chartSet.measurableSet

/-- Step function on `ℝ` representing color `c`'s rate across the chart. -/
noncomputable def rateFn (inp : RecordedMomentProblem n k M₀ D Color)
    (c : Color) (x : ℝ) : ℝ :=
  ∑ A : Fin M₀, (inp.cells A).toSet.indicator (fun _ => inp.rate₀ A c) x

/-- Step function on `ℝ` representing moment `r`'s weight across the chart. -/
noncomputable def weightFn (inp : RecordedMomentProblem n k M₀ D Color)
    (r : Fin D) (x : ℝ) : ℝ :=
  ∑ A : Fin M₀, (inp.cells A).toSet.indicator (fun _ => inp.weightVal r A) x

lemma rateFn_eq_on_cell (inp : RecordedMomentProblem n k M₀ D Color)
    (c : Color) (A : Fin M₀) {x : ℝ} (hx : x ∈ (inp.cells A).toSet) :
    inp.rateFn c x = inp.rate₀ A c := by
  unfold rateFn
  rw [Finset.sum_eq_single A]
  · exact Set.indicator_of_mem hx _
  · intro B _ hBA
    have hnot : x ∉ (inp.cells B).toSet :=
      Set.disjoint_left.mp (inp.hcells_disj hBA.symm) hx
    exact Set.indicator_of_notMem hnot _
  · intro h; exact False.elim (h (Finset.mem_univ A))

lemma weightFn_eq_on_cell (inp : RecordedMomentProblem n k M₀ D Color)
    (r : Fin D) (A : Fin M₀) {x : ℝ} (hx : x ∈ (inp.cells A).toSet) :
    inp.weightFn r x = inp.weightVal r A := by
  unfold weightFn
  rw [Finset.sum_eq_single A]
  · exact Set.indicator_of_mem hx _
  · intro B _ hBA
    have hnot : x ∉ (inp.cells B).toSet :=
      Set.disjoint_left.mp (inp.hcells_disj hBA.symm) hx
    exact Set.indicator_of_notMem hnot _
  · intro h; exact False.elim (h (Finset.mem_univ A))

/-- Compatibility of `inp` with valuation profile `V`: initial readings match `V` and every
scaled participating measure has mass at most `1` on `chartSet`. -/
def Compatible (inp : RecordedMomentProblem n k M₀ D Color)
    (V : Fin n → CakeValuation) : Prop :=
  (∀ (i : Fin k) (A : Fin M₀), inp.initVal i A = (V (inp.buyers i)).val (inp.cells A).toSet) ∧
  (∀ i : Fin k, inp.rowScale i * (V (inp.buyers i)).val inp.chartSet ≤ 1)

/-- Full postcondition for **Lemma A.5** (both general and log-free bounds):
disjoint `IsCakeBundle` pieces partitioning `inp.chartSet`, exact public readings of all output
atoms and all newly created boundaries in all `k` measures, every atom endpoint accounted for in
`origEndpoints ∪ newBoundaries`, and error `≤ e` in all `D` moment integrals. -/
def ValidResult [DecidableEq Color] (inp : RecordedMomentProblem n k M₀ D Color)
    (V : Fin n → CakeValuation) (e : ℝ) (res : MomentRoundingResult k M₀ Color) : Prop :=
  (∀ c : Color, IsCakeBundle (res.piece c)) ∧
  Pairwise (fun c₁ c₂ : Color => Disjoint (res.piece c₁) (res.piece c₂)) ∧
  (⋃ c : Color, res.piece c) = inp.chartSet ∧
  (∀ idx : Fin res.atoms.length,
    (res.atoms.get idx).cell.Valid ∧
    (res.atoms.get idx).cell.toSet ⊆ (inp.cells (res.atoms.get idx).origIdx).toSet) ∧
  Pairwise (fun i₁ i₂ : Fin res.atoms.length =>
    Disjoint (res.atoms.get i₁).cell.toSet (res.atoms.get i₂).cell.toSet) ∧
  (∀ (idx : Fin res.atoms.length) (i : Fin k),
    res.atomVal idx i = (V (inp.buyers i)).val (res.atoms.get idx).cell.toSet) ∧
  (∀ x ∈ res.newBoundaries, x ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ a ∈ res.atoms,
    (a.cell.a ∈ inp.origEndpoints ∨ a.cell.a ∈ res.newBoundaries) ∧
    (a.cell.b ∈ inp.origEndpoints ∨ a.cell.b ∈ res.newBoundaries)) ∧
  (∀ x ∈ res.newBoundaries, ∀ i : Fin k,
    res.boundaryPrefixVal x i = (V (inp.buyers i)).val (Set.Icc 0 x)) ∧
  (∀ r : Fin D,
    |inp.rowScale (inp.momentReader r) *
        (∫ x in res.piece (inp.momentColor r),
          inp.weightFn r x ∂(V (inp.buyers (inp.momentReader r))).measure) -
     inp.rowScale (inp.momentReader r) *
        (∫ x in inp.chartSet,
          (inp.rateFn (inp.momentColor r) x * inp.weightFn r x)
            ∂(V (inp.buyers (inp.momentReader r))).measure)| ≤ e)

end RecordedMomentProblem

/-! ### Bochner Set-Integral & Finite Disjoint-Union Helpers -/

private lemma val_finset_biUnion {α : Type*} [DecidableEq α] (v : CakeValuation)
    (s : Finset α) (F : α → Set ℝ)
    (hmeas : ∀ a ∈ s, MeasurableSet (F a))
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (F a) (F b)) :
    v.val (⋃ a ∈ s, F a) = ∑ a ∈ s, v.val (F a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a₀ s ha₀ ih =>
      have hU : (⋃ a ∈ insert a₀ s, F a) = F a₀ ∪ ⋃ a ∈ s, F a := by
        ext x; simp
      have hdisj₀ : Disjoint (F a₀) (⋃ a ∈ s, F a) := by
        rw [Set.disjoint_iUnion₂_right]
        intro b hb
        exact hdisj a₀ (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb)
          (fun h => ha₀ (h ▸ hb))
      have hmeas_s : MeasurableSet (⋃ a ∈ s, F a) :=
        s.measurableSet_biUnion fun b hb => hmeas b (Finset.mem_insert_of_mem hb)
      rw [hU, v.val_union_disjoint hdisj₀ hmeas_s, Finset.sum_insert ha₀,
        ih (fun b hb => hmeas b (Finset.mem_insert_of_mem hb))
          (fun b₁ hb₁ b₂ hb₂ hne =>
            hdisj b₁ (Finset.mem_insert_of_mem hb₁) b₂ (Finset.mem_insert_of_mem hb₂) hne)]

private lemma setIntegral_finset_biUnion_const_eq {α : Type*} [DecidableEq α]
    (v : CakeValuation) (s : Finset α) (F : α → Set ℝ) (f : ℝ → ℝ) (c : α → ℝ)
    (hmeas : ∀ a ∈ s, MeasurableSet (F a))
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (F a) (F b))
    (heq : ∀ a ∈ s, ∀ x ∈ F a, f x = c a) :
    (∫ x in (⋃ a ∈ s, F a), f x ∂v.measure) = ∑ a ∈ s, c a * v.val (F a) ∧
    IntegrableOn f (⋃ a ∈ s, F a) v.measure := by
  induction s using Finset.induction_on with
  | empty =>
      simp [IntegrableOn]
  | insert a₀ s ha₀ ih =>
      obtain ⟨hsum_s, hint_s⟩ := ih
        (fun b hb => hmeas b (Finset.mem_insert_of_mem hb))
        (fun b₁ hb₁ b₂ hb₂ hne =>
          hdisj b₁ (Finset.mem_insert_of_mem hb₁) b₂ (Finset.mem_insert_of_mem hb₂) hne)
        (fun b hb => heq b (Finset.mem_insert_of_mem hb))
      have hU : (⋃ a ∈ insert a₀ s, F a) = F a₀ ∪ ⋃ a ∈ s, F a := by
        ext x; simp
      have hmeas₀ : MeasurableSet (F a₀) := hmeas a₀ (Finset.mem_insert_self _ _)
      have hmeas_s : MeasurableSet (⋃ a ∈ s, F a) :=
        s.measurableSet_biUnion fun b hb => hmeas b (Finset.mem_insert_of_mem hb)
      have hdisj₀ : Disjoint (F a₀) (⋃ a ∈ s, F a) := by
        rw [Set.disjoint_iUnion₂_right]
        intro b hb
        exact hdisj a₀ (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb)
          (fun h => ha₀ (h ▸ hb))
      have heq₀ : Set.EqOn (fun _ : ℝ => c a₀) f (F a₀) :=
        fun x hx => (heq a₀ (Finset.mem_insert_self _ _) x hx).symm
      have hint₀ : IntegrableOn f (F a₀) v.measure :=
        (integrableOn_const (hs := measure_ne_top v.measure (F a₀))).congr_fun heq₀ hmeas₀
      have hint_u : IntegrableOn f (F a₀ ∪ ⋃ a ∈ s, F a) v.measure :=
        hint₀.union hint_s
      rw [hU]
      refine ⟨?_, hint_u⟩
      rw [setIntegral_union hdisj₀ hmeas_s hint₀ hint_s, hsum_s, Finset.sum_insert ha₀,
        setIntegral_congr_fun hmeas₀ heq₀.symm, setIntegral_const]
      simp [CakeValuation.val, smul_eq_mul, mul_comm]

private lemma setIntegral_weightFn_subset {n k M₀ D : ℕ} {Color : Type} [Fintype Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (v : CakeValuation) (r : Fin D)
    {Y : Set ℝ} (hY_meas : MeasurableSet Y) (hY_sub : Y ⊆ inp.chartSet) :
    (∫ x in Y, inp.weightFn r x ∂v.measure) =
      ∑ A : Fin M₀, inp.weightVal r A * v.val (Y ∩ (inp.cells A).toSet) := by
  have hY_eq : Y = ⋃ A ∈ (Finset.univ : Finset (Fin M₀)), Y ∩ (inp.cells A).toSet := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff, exists_true_left]
    refine ⟨fun hx => ?_, fun ⟨A, hx, _⟩ => hx⟩
    have hxC := hY_sub hx
    rw [RecordedMomentProblem.chartSet, Set.mem_iUnion] at hxC
    rcases hxC with ⟨A, hxA⟩
    exact ⟨A, hx, hxA⟩
  have h := (setIntegral_finset_biUnion_const_eq v Finset.univ
    (fun A : Fin M₀ => Y ∩ (inp.cells A).toSet) (inp.weightFn r) (inp.weightVal r)
    (fun A _ => hY_meas.inter (inp.hcells_valid A).measurableSet)
    (fun A _ B _ hne =>
      (inp.hcells_disj hne).mono Set.inter_subset_right Set.inter_subset_right)
    (fun A _ x hx => inp.weightFn_eq_on_cell r A hx.2)).1
  rwa [← hY_eq] at h

private lemma setIntegral_rate_mul_weightFn {n k M₀ D : ℕ} {Color : Type} [Fintype Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (v : CakeValuation)
    (c : Color) (r : Fin D) :
    (∫ x in inp.chartSet, (inp.rateFn c x * inp.weightFn r x) ∂v.measure) =
      ∑ A : Fin M₀, (inp.rate₀ A c * inp.weightVal r A) * v.val (inp.cells A).toSet := by
  have hU : inp.chartSet = ⋃ A ∈ (Finset.univ : Finset (Fin M₀)), (inp.cells A).toSet := by
    ext x; simp [RecordedMomentProblem.chartSet]
  rw [hU]
  exact (setIntegral_finset_biUnion_const_eq v Finset.univ
    (fun A : Fin M₀ => (inp.cells A).toSet)
    (fun x => inp.rateFn c x * inp.weightFn r x)
    (fun A => inp.rate₀ A c * inp.weightVal r A)
    (fun A _ => (inp.hcells_valid A).measurableSet)
    (fun A _ B _ hne => inp.hcells_disj hne)
    (fun A _ x hx => by rw [inp.rateFn_eq_on_cell c A hx, inp.weightFn_eq_on_cell r A hx])).1

private lemma list_sum_fin_get {α : Type*} (f : α → ℝ) :
    ∀ (xs : List α), (∑ idx : Fin xs.length, f (xs.get idx)) = (xs.map f).sum
  | [] => by simp
  | a :: rest => by
      change (∑ idx : Fin (rest.length + 1), f ((a :: rest).get idx)) = (List.map f (a :: rest)).sum
      rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons]
      congr 1
      exact list_sum_fin_get f rest

private lemma list_nat_sum_fin_get {α : Type*} (f : α → ℕ) :
    ∀ (xs : List α), (∑ idx : Fin xs.length, f (xs.get idx)) = (xs.map f).sum
  | [] => by simp
  | a :: rest => by
      change (∑ idx : Fin (rest.length + 1), f ((a :: rest).get idx)) = (List.map f (a :: rest)).sum
      rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons]
      congr 1
      exact list_nat_sum_fin_get f rest

private lemma subset_list_biUnion {α : Type*} (F : α → Set ℝ) {xs : List α} {a : α}
    (ha : a ∈ xs) : F a ⊆ ⋃ x ∈ xs, F x :=
  fun _ hx => Set.mem_iUnion₂.mpr ⟨a, ha, hx⟩

private lemma list_biUnion_append {α : Type*} (F : α → Set ℝ) (L₁ L₂ : List α) :
    (⋃ x ∈ L₁ ++ L₂, F x) = (⋃ x ∈ L₁, F x) ∪ (⋃ x ∈ L₂, F x) := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_union, List.mem_append]
  exact ⟨fun ⟨a, ha, hy⟩ => ha.imp (fun h => ⟨a, h, hy⟩) (fun h => ⟨a, h, hy⟩),
    fun h => h.elim (fun ⟨a, ha, hy⟩ => ⟨a, Or.inl ha, hy⟩)
      (fun ⟨a, ha, hy⟩ => ⟨a, Or.inr ha, hy⟩)⟩

private lemma list_pairwise_get_ne {α : Type*} {R : α → α → Prop}
    (hR : ∀ x y, R x y → R y x) :
    ∀ {xs : List α}, xs.Pairwise R → ∀ (i j : Fin xs.length), i ≠ j → R (xs.get i) (xs.get j)
  | [], _, i, _, _ => Fin.elim0 i
  | a :: rest, hpw, i, j, hne => by
      rcases List.pairwise_cons.mp hpw with ⟨ha_rest, hpw_rest⟩
      revert hne
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · intro hne; exact False.elim (hne rfl)
      · intro _; exact ha_rest (rest.get j') (List.get_mem rest j')
      · intro _; exact hR _ _ (ha_rest (rest.get i') (List.get_mem rest i'))
      · intro hne; exact list_pairwise_get_ne hR hpw_rest i' j' (fun h => hne (congrArg Fin.succ h))

private lemma list_perm_filter_not {α : Type*} (p : α → Bool) :
    ∀ (xs : List α), (xs.filter p ++ xs.filter (fun a => !p a)).Perm xs
  | [] => List.Perm.nil
  | a :: rest => by
      by_cases hp : p a = true
      · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
          List.cons_append]
        exact (list_perm_filter_not p rest).cons a
      · have hpf : p a = false := Bool.eq_false_iff.mpr hp
        simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        exact List.perm_middle.trans ((list_perm_filter_not p rest).cons a)

private lemma val_list_disjoint_union {α : Type*} (v : CakeValuation) (F : α → Set ℝ) :
    ∀ (xs : List α),
      (∀ a ∈ xs, MeasurableSet (F a)) →
      xs.Pairwise (fun a b => Disjoint (F a) (F b)) →
      v.val (⋃ a ∈ xs, F a) = (xs.map (fun a => v.val (F a))).sum
  | [], _, _ => by simp
  | a₀ :: rest, hmeas, hpw => by
      rcases List.pairwise_cons.mp hpw with ⟨hdisj₀, hpw_rest⟩
      have hU : (⋃ a ∈ a₀ :: rest, F a) = F a₀ ∪ ⋃ a ∈ rest, F a := by
        ext x; simp
      have hdisj_u : Disjoint (F a₀) (⋃ a ∈ rest, F a) := by
        rw [Set.disjoint_iUnion₂_right]
        exact hdisj₀
      have hmeas_u : MeasurableSet (⋃ a ∈ rest, F a) := by
        classical
        have : (⋃ a ∈ rest, F a) = ⋃ a ∈ rest.toFinset, F a := by simp
        rw [this]
        exact rest.toFinset.measurableSet_biUnion fun b hb =>
          hmeas b (List.mem_cons_of_mem _ (List.mem_toFinset.mp hb))
      rw [hU, v.val_union_disjoint hdisj_u hmeas_u, List.map_cons, List.sum_cons,
        val_list_disjoint_union v F rest (fun b hb => hmeas b (List.mem_cons_of_mem _ hb)) hpw_rest]

/-! ### Shared Rounding State, Vertex-Freezing, and Finalization -/

/-- A permanently frozen cell assigned to a single color `color`, with known public readings in all
`k` participating measures. -/
private structure FrozenEntry (k M₀ : ℕ) (Color : Type) where
  cell : ChartCell
  origIdx : Fin M₀
  color : Color
  pubVal : Fin k → ℝ

/-- A surviving fractional cell with active color support `supp`, feasible rates `p`, and known
public readings in all `k` participating measures. -/
private structure LiveEntry (k M₀ : ℕ) (Color : Type) where
  cell : ChartCell
  origIdx : Fin M₀
  supp : Finset Color
  p : Color → ℝ
  pubVal : Fin k → ℝ

/-- State maintained across rounds/blocks of Lemma A.5. -/
private structure RoundingState (k M₀ : ℕ) (Color : Type) where
  frozen : List (FrozenEntry k M₀ Color)
  live : List (LiveEntry k M₀ Color)
  newBounds : Finset ℝ

/-- Readers `i : Fin k` appearing in at least one prescribed moment for a color `c ∈ S`
(line 1364–1365: "A reader is active on a cell if she has a moment for a supported color there"). -/
def activeReaders {n k M₀ D : ℕ} {Color : Type} [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (S : Finset Color) : Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k =>
    ∃ r : Fin D, inp.momentReader r = i ∧ inp.momentColor r ∈ S)

lemma activeReaders_mono {n k M₀ D : ℕ} {Color : Type} [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color) {S₁ S₂ : Finset Color} (h : S₁ ⊆ S₂) :
    activeReaders inp S₁ ⊆ activeReaders inp S₂ := by
  intro i hi
  simp only [activeReaders, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  rcases hi with ⟨r, hr1, hr2⟩
  exact ⟨r, hr1, h hr2⟩

/-- Scaled active reader mass `∑_{i ∈ activeReaders S} rowScale i * V_{buyers i}(C)` of cell `C`. -/
noncomputable def activeMass {n k M₀ D : ℕ} {Color : Type} [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (V : Fin n → CakeValuation)
    (S : Finset Color) (C : ChartCell) : ℝ :=
  ∑ i ∈ activeReaders inp S, inp.rowScale i * (V (inp.buyers i)).val C.toSet

lemma activeMass_mono_supp {n k M₀ D : ℕ} {Color : Type} [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (V : Fin n → CakeValuation)
    {S₁ S₂ : Finset Color} (h : S₁ ⊆ S₂) (C : ChartCell) :
    activeMass inp V S₁ C ≤ activeMass inp V S₂ C :=
  Finset.sum_le_sum_of_subset_of_nonneg (activeReaders_mono inp h) fun i _ _ =>
    mul_nonneg (inp.hscale_nn i) ((V (inp.buyers i)).val_nonneg _)

/-- Exact target value of moment `r : Fin D`. -/
noncomputable def targetMomentVal {n k M₀ D : ℕ} {Color : Type} [Fintype Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (V : Fin n → CakeValuation) (r : Fin D) : ℝ :=
  inp.rowScale (inp.momentReader r) *
    ∑ A : Fin M₀, (inp.rate₀ A (inp.momentColor r) * inp.weightVal r A) *
      (V (inp.buyers (inp.momentReader r))).val (inp.cells A).toSet

private def stateAllCells {k M₀ : ℕ} {Color : Type} (st : RoundingState k M₀ Color) :
    List ChartCell :=
  st.frozen.map (·.cell) ++ st.live.map (·.cell)

/-- Complete invariant of `RoundingState` with active-mass bound `massBound`. -/
private def StateValid {n k M₀ D : ℕ} {Color : Type} [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (V : Fin n → CakeValuation)
    (massBound : ℝ) (st : RoundingState k M₀ Color) : Prop :=
  (∀ fe ∈ st.frozen,
    fe.cell.Valid ∧
    fe.cell.toSet ⊆ (inp.cells fe.origIdx).toSet ∧
    (fe.cell.a ∈ inp.origEndpoints ∨ fe.cell.a ∈ st.newBounds) ∧
    (fe.cell.b ∈ inp.origEndpoints ∨ fe.cell.b ∈ st.newBounds) ∧
    (∀ i : Fin k, fe.pubVal i = (V (inp.buyers i)).val fe.cell.toSet)) ∧
  (∀ le ∈ st.live,
    le.cell.Valid ∧
    le.cell.toSet ⊆ (inp.cells le.origIdx).toSet ∧
    (le.cell.a ∈ inp.origEndpoints ∨ le.cell.a ∈ st.newBounds) ∧
    (le.cell.b ∈ inp.origEndpoints ∨ le.cell.b ∈ st.newBounds) ∧
    le.supp.Nonempty ∧
    (∀ c, 0 ≤ le.p c) ∧
    (∀ c, c ∉ le.supp → le.p c = 0) ∧
    (∑ c : Color, le.p c = 1) ∧
    (∀ i : Fin k, le.pubVal i = (V (inp.buyers i)).val le.cell.toSet) ∧
    activeMass inp V le.supp le.cell ≤ massBound) ∧
  (∀ x ∈ st.newBounds, x ∈ Set.Icc (0 : ℝ) 1) ∧
  (stateAllCells st).Pairwise (fun C₁ C₂ => Disjoint C₁.toSet C₂.toSet) ∧
  (⋃ C ∈ stateAllCells st, C.toSet) = inp.chartSet ∧
  (∀ r : Fin D,
    let c_r := inp.momentColor r
    let i_r := inp.momentReader r
    (st.frozen.map (fun fe =>
      if fe.color = c_r then
        inp.rowScale i_r * inp.weightVal r fe.origIdx * (V (inp.buyers i_r)).val fe.cell.toSet
      else 0)).sum +
    (st.live.map (fun le =>
      le.p c_r * inp.rowScale i_r * inp.weightVal r le.origIdx *
        (V (inp.buyers i_r)).val le.cell.toSet)).sum =
      targetMomentVal inp V r)

/-- Initial rounding state from `inp` (`massBound = k`, `newBounds = ∅`). -/
private def initRoundingState {n k M₀ D : ℕ} {Color : Type} [Fintype Color]
    (inp : RecordedMomentProblem n k M₀ D Color) : RoundingState k M₀ Color :=
  { frozen := []
    live := (List.finRange M₀).map fun A =>
      { cell := inp.cells A
        origIdx := A
        supp := Finset.univ
        p := inp.rate₀ A
        pubVal := fun i => inp.initVal i A }
    newBounds := ∅ }

private lemma stateValid_init {n k M₀ D : ℕ} {Color : Type} [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (V : Fin n → CakeValuation)
    (hcompat : inp.Compatible V) :
    StateValid inp V (k : ℝ) (initRoundingState inp) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ h; simp [initRoundingState] at h
  · intro le hle
    simp only [initRoundingState, List.mem_map, List.mem_finRange, true_and] at hle
    rcases hle with ⟨A, rfl⟩
    refine ⟨inp.hcells_valid A, Set.Subset.rfl,
      Or.inl (inp.mem_origEndpoints_a A), Or.inl (inp.mem_origEndpoints_b A),
      ⟨inp.defaultColor, Finset.mem_univ _⟩, inp.hrate_nn A,
      fun _ hc => False.elim (hc (Finset.mem_univ _)),
      inp.hrate_sum A, fun i => hcompat.1 i A, ?_⟩
    unfold activeMass
    calc ∑ i ∈ activeReaders inp Finset.univ, inp.rowScale i * (V (inp.buyers i)).val (inp.cells A).toSet
        ≤ ∑ i : Fin k, inp.rowScale i * (V (inp.buyers i)).val (inp.cells A).toSet :=
          Finset.sum_le_univ_sum_of_nonneg fun i =>
            mul_nonneg (inp.hscale_nn i) ((V (inp.buyers i)).val_nonneg _)
      _ ≤ ∑ _i : Fin k, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hsub : (inp.cells A).toSet ⊆ inp.chartSet :=
            Set.subset_iUnion (fun B => (inp.cells B).toSet) A
          exact le_trans
            (mul_le_mul_of_nonneg_left ((V (inp.buyers i)).val_mono hsub) (inp.hscale_nn i))
            (hcompat.2 i)
      _ = (k : ℝ) := by simp
  · intro x hx; simp [initRoundingState] at hx
  · have hcells_eq : stateAllCells (initRoundingState inp) = (List.finRange M₀).map inp.cells := by
      simp [stateAllCells, initRoundingState, List.map_map, Function.comp_def]
    rw [hcells_eq, List.pairwise_map]
    exact (List.nodup_finRange M₀).pairwise_of_forall_ne fun A _ B _ hne => inp.hcells_disj hne
  · have hcells_eq : stateAllCells (initRoundingState inp) = (List.finRange M₀).map inp.cells := by
      simp [stateAllCells, initRoundingState, List.map_map, Function.comp_def]
    rw [hcells_eq]
    ext x
    simp [RecordedMomentProblem.chartSet, List.mem_finRange]
  · intro r
    simp only [initRoundingState, List.map_nil, List.sum_nil, zero_add, List.map_map,
      Function.comp_def]
    rw [← list_sum_fin_get (fun A : Fin M₀ =>
      inp.rate₀ A (inp.momentColor r) * inp.rowScale (inp.momentReader r) *
        inp.weightVal r A * (V (inp.buyers (inp.momentReader r))).val (inp.cells A).toSet)
      (List.finRange M₀)]
    unfold targetMomentVal
    rw [Finset.mul_sum]
    have hbij : (∑ idx : Fin (List.finRange M₀).length,
        inp.rate₀ ((List.finRange M₀).get idx) (inp.momentColor r) *
          inp.rowScale (inp.momentReader r) *
          inp.weightVal r ((List.finRange M₀).get idx) *
          (V (inp.buyers (inp.momentReader r))).val (inp.cells ((List.finRange M₀).get idx)).toSet) =
      ∑ A : Fin M₀,
        inp.rowScale (inp.momentReader r) *
          ((inp.rate₀ A (inp.momentColor r) * inp.weightVal r A) *
            (V (inp.buyers (inp.momentReader r))).val (inp.cells A).toSet) := by
      refine Finset.sum_bij (fun idx _ => (List.finRange M₀).get idx)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => by
          have := (List.nodup_finRange M₀).get_inj_iff.mp h
          exact this)
        (fun A _ => by
          obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (List.mem_finRange A)
          exact ⟨idx, Finset.mem_univ _, hidx⟩)
        (fun idx _ => by ring)
    exact hbij

/-- Pure vertex-sparsification and integral-cell freezing step (0 queries, lines 1361–1366):
reduces `st.live` to at most `D` fractional cells (`2 ≤ le.supp.card`) with at most `2 * D`
supported cell-color pairs in total, moving all 1-color cells into `st.frozen`. -/
private noncomputable def vertexFreezeState {n k M₀ D : ℕ} {Color : Type}
    [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color)
    (st : RoundingState k M₀ Color) : RoundingState k M₀ Color :=
  let M := st.live.length
  if h_valid : (∀ u : Fin M, ∀ c, 0 ≤ (st.live.get u).p c) ∧
               (∀ u : Fin M, ∑ c : Color, (st.live.get u).p c = 1) then
    let W : Fin D → Fin M → Color → ℝ := fun r u c =>
      if c = inp.momentColor r then
        inp.rowScale (inp.momentReader r) * inp.weightVal r (st.live.get u).origIdx *
          (st.live.get u).pubVal (inp.momentReader r)
      else 0
    let hex := bfs_rate_sparsification W (fun u => (st.live.get u).p) h_valid.1 h_valid.2
    let p' : Fin M → Color → ℝ := Classical.choose hex
    let intIdx : List (Fin M) :=
      (List.finRange M).filter (fun u => decide ((rateSupp p' u).card < 2))
    let fracIdx : List (Fin M) :=
      (List.finRange M).filter (fun u => !decide ((rateSupp p' u).card < 2))
    let newFrozen : List (FrozenEntry k M₀ Color) :=
      intIdx.map fun u =>
        let le := st.live.get u
        let c₀ := if hne : (rateSupp p' u).Nonempty then hne.choose else inp.defaultColor
        { cell := le.cell, origIdx := le.origIdx, color := c₀, pubVal := le.pubVal }
    let newLive : List (LiveEntry k M₀ Color) :=
      fracIdx.map fun u =>
        let le := st.live.get u
        { cell := le.cell
          origIdx := le.origIdx
          supp := rateSupp p' u
          p := p' u
          pubVal := le.pubVal }
    { frozen := st.frozen ++ newFrozen
      live := newLive
      newBounds := st.newBounds }
  else
    st

private lemma vertexFreezeState_spec {n k M₀ D : ℕ} {Color : Type}
    [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (V : Fin n → CakeValuation)
    {massBound : ℝ} {st : RoundingState k M₀ Color}
    (hst : StateValid inp V massBound st) :
    let st' := vertexFreezeState inp st
    StateValid inp V massBound st' ∧
    st'.newBounds = st.newBounds ∧
    st'.live.length ≤ D ∧
    (∀ le ∈ st'.live, 2 ≤ le.supp.card) ∧
    (st'.live.map (fun le => le.supp.card)).sum ≤ 2 * D := by
  rcases hst with ⟨hfroz, hlive, hbounds, hdisj, hunion, hmom⟩
  let M := st.live.length
  have h_valid : (∀ u : Fin M, ∀ c, 0 ≤ (st.live.get u).p c) ∧
      (∀ u : Fin M, ∑ c : Color, (st.live.get u).p c = 1) :=
    ⟨fun u => (hlive _ (List.get_mem st.live u)).2.2.2.2.2.1,
     fun u => (hlive _ (List.get_mem st.live u)).2.2.2.2.2.2.2.1⟩
  let W : Fin D → Fin M → Color → ℝ := fun r u c =>
    if c = inp.momentColor r then
      inp.rowScale (inp.momentReader r) * inp.weightVal r (st.live.get u).origIdx *
        (st.live.get u).pubVal (inp.momentReader r)
    else 0
  let hex := bfs_rate_sparsification W (fun u => (st.live.get u).p) h_valid.1 h_valid.2
  let p' : Fin M → Color → ℝ := Classical.choose hex
  rcases Classical.choose_spec hex with
    ⟨hp'_nn, hp'_supp, hp'_sum, hp'_mom, hp'_ge1, _, hp'_frac_card, hp'_frac_tot⟩
  have hst'_eq : vertexFreezeState inp st =
      let intIdx := (List.finRange M).filter (fun u => decide ((rateSupp p' u).card < 2))
      let fracIdx := (List.finRange M).filter (fun u => !decide ((rateSupp p' u).card < 2))
      { frozen := st.frozen ++ intIdx.map (fun u =>
          let le := st.live.get u
          let c₀ := if hne : (rateSupp p' u).Nonempty then hne.choose else inp.defaultColor
          { cell := le.cell, origIdx := le.origIdx, color := c₀, pubVal := le.pubVal })
        live := fracIdx.map (fun u =>
          let le := st.live.get u
          { cell := le.cell, origIdx := le.origIdx, supp := rateSupp p' u,
            p := p' u, pubVal := le.pubVal })
        newBounds := st.newBounds } := by
    unfold vertexFreezeState
    exact dite_eq_left_of_eq_true (eq_true h_valid)
  set st' := vertexFreezeState inp st
  let intIdx := (List.finRange M).filter (fun u => decide ((rateSupp p' u).card < 2))
  let fracIdx := (List.finRange M).filter (fun u => !decide ((rateSupp p' u).card < 2))
  have hsupp_sub : ∀ u : Fin M, rateSupp p' u ⊆ (st.live.get u).supp := by
    intro u c hc
    have hpos : 0 < (st.live.get u).p c := hp'_supp u c (mem_rateSupp.mp hc)
    by_contra hnot
    have h0 := (hlive _ (List.get_mem st.live u)).2.2.2.2.2.2.1 c hnot
    linarith
  have hsupp_ne : ∀ u : Fin M, (rateSupp p' u).Nonempty :=
    fun u => Finset.card_pos.mp (hp'_ge1 u)
  -- For `u ∈ intIdx`, `(rateSupp p' u).card = 1`, so `p' u c = if c = c₀ then 1 else 0`
  have hint_rate : ∀ u ∈ intIdx,
      let c₀ := if hne : (rateSupp p' u).Nonempty then hne.choose else inp.defaultColor
      ∀ c : Color, p' u c = if c = c₀ then 1 else 0 := by
    intro u hu
    dsimp only []
    have hlt2 : (rateSupp p' u).card < 2 := by
      simpa [intIdx] using (List.mem_filter.mp hu).2
    have hge1 : 1 ≤ (rateSupp p' u).card := hp'_ge1 u
    have hcard1 : (rateSupp p' u).card = 1 := by omega
    have hne := hsupp_ne u
    let c₀ : Color := if h : (rateSupp p' u).Nonempty then h.choose else inp.defaultColor
    have hc₀_eq : c₀ = hne.choose := dite_eq_left_of_eq_true (eq_true hne)
    have hc₀_mem : c₀ ∈ rateSupp p' u := hc₀_eq ▸ hne.choose_spec
    have hsing : rateSupp p' u = {c₀} := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
      rw [ha] at hc₀_mem
      rw [ha, Finset.mem_singleton.mp hc₀_mem]
    have hout : ∀ c : Color, c ≠ c₀ → p' u c = 0 := by
      intro c hne_c
      have hnot : c ∉ rateSupp p' u := by rw [hsing]; simpa using hne_c
      have hnot_pos : ¬ (0 < p' u c) := fun hp => hnot (mem_rateSupp.mpr hp)
      linarith [hp'_nn u c]
    have hin : p' u c₀ = 1 := by
      have hsum := hp'_sum u
      rw [Finset.sum_eq_single c₀ (fun c _ hne_c => hout c hne_c)
        (fun h => False.elim (h (Finset.mem_univ c₀)))] at hsum
      exact hsum
    intro c
    by_cases hcc : c = c₀
    · rw [hcc, ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]; exact hin
    · rw [ite_eq_right_iff.mpr (fun h => False.elim (hcc h))]; exact hout c hcc
  -- Permutation of `stateAllCells st'` and `stateAllCells st`
  have hperm_idx : (intIdx ++ fracIdx).Perm (List.finRange M) :=
    list_perm_filter_not (fun u => decide ((rateSupp p' u).card < 2)) (List.finRange M)
  have hlive_eq_map : st.live = (List.finRange M).map st.live.get := by
    ext idx le
    simp [M]
  have hall_perm : (stateAllCells st').Perm (stateAllCells st) := by
    have h1 : stateAllCells st' =
        st.frozen.map (·.cell) ++ ((intIdx ++ fracIdx).map (fun u => (st.live.get u).cell)) := by
      rw [hst'_eq]
      simp only [stateAllCells, List.map_append, List.map_map, Function.comp_def, List.append_assoc]
      rfl
    have h2 : stateAllCells st =
        st.frozen.map (·.cell) ++ ((List.finRange M).map (fun u => (st.live.get u).cell)) := by
      unfold stateAllCells
      congr 1
      conv_lhs => rw [hlive_eq_map]
      simp only [List.map_map, Function.comp_def]
    rw [h1, h2]
    exact (hperm_idx.map _).append_left _
  have hFrac_eq :
      fracIdx.toFinset = @Finset.filter (Fin M) (fun u => 2 ≤ (rateSupp p' u).card)
        (Classical.decPred _) Finset.univ := by
    ext u
    rw [List.mem_toFinset, @Finset.mem_filter (Fin M) _ (Classical.decPred _) Finset.univ u]
    simp only [fracIdx, List.mem_filter, List.mem_finRange, true_and, Finset.mem_univ,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  have hfracIdx_nodup : fracIdx.Nodup := (List.nodup_finRange M).filter _
  have hfrac_len : st'.live.length ≤ D := by
    rw [hst'_eq]
    dsimp
    rw [List.length_map, ← List.toFinset_card_of_nodup hfracIdx_nodup, hFrac_eq]
    exact hp'_frac_card
  have hfrac_ge2 : ∀ le ∈ st'.live, 2 ≤ le.supp.card := by
    rw [hst'_eq]
    intro le hle
    rcases List.mem_map.mp hle with ⟨u, hu, rfl⟩
    have : ¬ ((rateSupp p' u).card < 2) := by
      simpa [fracIdx] using (List.mem_filter.mp hu).2
    dsimp; omega
  have hfrac_sum : (st'.live.map (fun le => le.supp.card)).sum ≤ 2 * D := by
    have hsum_eq : (st'.live.map (fun le => le.supp.card)).sum =
        ∑ u ∈ fracIdx.toFinset, (rateSupp p' u).card := by
      rw [hst'_eq]
      dsimp
      rw [List.map_map]
      have : (fracIdx.map (fun u => (rateSupp p' u).card)).sum =
          ∑ u ∈ fracIdx.toFinset, (rateSupp p' u).card := by
        rw [← List.sum_toFinset _ hfracIdx_nodup]
      exact this
    rw [hsum_eq, hFrac_eq]
    exact hp'_frac_tot
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hfrac_len, hfrac_ge2, hfrac_sum⟩
  · -- Frozen entries valid
    rw [hst'_eq]; dsimp
    intro fe hfe
    rcases List.mem_append.mp hfe with h_old | h_new
    · exact hfroz fe h_old
    · rcases List.mem_map.mp h_new with ⟨u, _, rfl⟩
      have hlu := hlive _ (List.get_mem st.live u)
      exact ⟨hlu.1, hlu.2.1, hlu.2.2.1, hlu.2.2.2.1, hlu.2.2.2.2.2.2.2.2.1⟩
  · -- Live entries valid
    rw [hst'_eq]; dsimp
    intro le hle
    rcases List.mem_map.mp hle with ⟨u, _, rfl⟩
    have hlu := hlive _ (List.get_mem st.live u)
    refine ⟨hlu.1, hlu.2.1, hlu.2.2.1, hlu.2.2.2.1, hsupp_ne u, hp'_nn u, ?_, hp'_sum u,
      hlu.2.2.2.2.2.2.2.2.1, ?_⟩
    · intro c hc
      have hnot : ¬ (0 < p' u c) := fun hp => hc (mem_rateSupp.mpr hp)
      linarith [hp'_nn u c]
    · exact le_trans (activeMass_mono_supp inp V (hsupp_sub u) _) hlu.2.2.2.2.2.2.2.2.2
  · rw [hst'_eq]; exact hbounds
  · exact hdisj.perm hall_perm.symm (fun {_ _} h => Disjoint.symm h)
  · rw [← hunion]
    ext x
    simp only [Set.mem_iUnion, hall_perm.mem_iff]
  · -- Exact moment conservation
    intro r
    let c_r := inp.momentColor r
    let i_r := inp.momentReader r
    let term_u : Fin M → ℝ := fun u =>
      p' u c_r * inp.rowScale i_r * inp.weightVal r (st.live.get u).origIdx *
        (V (inp.buyers i_r)).val (st.live.get u).cell.toSet
    have hnew_sum :
        ((intIdx.map (fun u =>
          let le := st.live.get u
          let c₀ := if hne : (rateSupp p' u).Nonempty then hne.choose else inp.defaultColor
          if c₀ = c_r then
            inp.rowScale i_r * inp.weightVal r le.origIdx * (V (inp.buyers i_r)).val le.cell.toSet
          else 0)).sum) +
        ((fracIdx.map (fun u => term_u u)).sum) =
        ∑ u : Fin M, term_u u := by
      have hint_eq : (intIdx.map (fun u =>
          let le := st.live.get u
          let c₀ := if hne : (rateSupp p' u).Nonempty then hne.choose else inp.defaultColor
          if c₀ = c_r then
            inp.rowScale i_r * inp.weightVal r le.origIdx * (V (inp.buyers i_r)).val le.cell.toSet
          else 0)) = intIdx.map term_u := by
        refine List.map_congr_left fun u hu => ?_
        have hrate := hint_rate u hu c_r
        dsimp [term_u]
        rw [hrate]
        set c₀ := if hne : (rateSupp p' u).Nonempty then hne.choose else inp.defaultColor
        by_cases hcc : c₀ = c_r
        · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hcc)),
              ite_eq_left_iff.mpr (fun h => False.elim (h hcc.symm))]
          ring
        · rw [ite_eq_right_iff.mpr (fun h => False.elim (hcc h)),
              ite_eq_right_iff.mpr (fun h => False.elim (hcc h.symm))]
          ring
      rw [hint_eq, ← List.sum_append, ← List.map_append,
        (hperm_idx.map term_u).sum_eq, ← list_sum_fin_get term_u (List.finRange M)]
      refine Finset.sum_bij (fun idx _ => (List.finRange M).get idx)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => (List.nodup_finRange M).get_inj_iff.mp h)
        (fun u _ => by
          obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (List.mem_finRange u)
          exact ⟨idx, Finset.mem_univ _, hidx⟩)
        (fun _ _ => rfl)
    have hW_eq : ∀ q : Fin M → Color → ℝ,
        (∑ u : Fin M, ∑ c : Color, W r u c * q u c) =
          ∑ u : Fin M, q u c_r * inp.rowScale i_r * inp.weightVal r (st.live.get u).origIdx *
            (V (inp.buyers i_r)).val (st.live.get u).cell.toSet := by
      intro q
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single c_r]
      · have hpub : (st.live.get u).pubVal i_r =
            (V (inp.buyers i_r)).val (st.live.get u).cell.toSet :=
          (hlive _ (List.get_mem st.live u)).2.2.2.2.2.2.2.2.1 i_r
        have hW_cr : W r u c_r =
            inp.rowScale i_r * inp.weightVal r (st.live.get u).origIdx *
              (st.live.get u).pubVal i_r := by
          dsimp [W, c_r, i_r]
          exact ite_eq_left_iff.mpr (fun h => False.elim (h rfl))
        rw [hW_cr, hpub]
        ring
      · intro c _ hne
        dsimp [W, c_r] at hne ⊢
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hne h)), zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ c_r))
    have hbfs_r := hp'_mom r
    rw [hW_eq p', hW_eq (fun u => (st.live.get u).p)] at hbfs_r
    have hold_live : (∑ u : Fin M,
        (st.live.get u).p c_r * inp.rowScale i_r * inp.weightVal r (st.live.get u).origIdx *
          (V (inp.buyers i_r)).val (st.live.get u).cell.toSet) =
        (st.live.map (fun le =>
          le.p c_r * inp.rowScale i_r * inp.weightVal r le.origIdx *
            (V (inp.buyers i_r)).val le.cell.toSet)).sum :=
      list_sum_fin_get (fun le : LiveEntry k M₀ Color =>
        le.p c_r * inp.rowScale i_r * inp.weightVal r le.origIdx *
          (V (inp.buyers i_r)).val le.cell.toSet) st.live
    rw [hst'_eq]
    dsimp only []
    rw [List.map_append, List.sum_append, List.map_map, List.map_map, add_assoc]
    simp only [Function.comp_def]
    dsimp only [c_r, i_r, term_u] at hnew_sum hbfs_r hold_live ⊢
    rw [hnew_sum, hbfs_r, hold_live]
    exact hmom r
  · rw [hst'_eq]

/-- Read prefix values `[0, x]` in all `k` participating measures for every `x ∈ B`
(`≤ k * B.card` queries). -/
private noncomputable def readBoundaryPrefixes {n k M₀ D : ℕ} {Color : Type} [Fintype Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (B : Finset ℝ) :
    RWTree n (ℝ → Fin k → ℝ) :=
  letI := Classical.decEq ℝ
  runOnList B (fun _ _ => 0)
    (fun x =>
      let xc := min 1 (max 0 x)
      runOnFinset Finset.univ (fun _ => 0)
        (fun i => RWTree.askEval (inp.buyers i) 0 xc))
    (B.sort (· ≤ ·))

private lemma spec_readBoundaryPrefixes {n k M₀ D : ℕ} {Color : Type} [Fintype Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (V : Fin n → CakeValuation)
    (B : Finset ℝ) (hB : ∀ x ∈ B, x ∈ Set.Icc (0 : ℝ) 1) :
    RWTree.Spec V
      (fun pref => ∀ x ∈ B, ∀ i : Fin k, pref x i = (V (inp.buyers i)).val (Set.Icc 0 x))
      (k * B.card)
      (readBoundaryPrefixes inp B) := by
  classical
  have hone : ∀ x ∈ B,
      RWTree.Spec V
        (fun row : Fin k → ℝ => ∀ i : Fin k, row i = (V (inp.buyers i)).val (Set.Icc 0 x))
        k
        (let xc := min 1 (max 0 x)
         runOnFinset Finset.univ (fun _ => 0)
           (fun i => RWTree.askEval (inp.buyers i) 0 xc)) := by
    intro x hx
    rcases hB x hx with ⟨hx0, hx1⟩
    have hxc : min 1 (max 0 x) = x := by
      rw [max_eq_right hx0, min_eq_right hx1]
    have hcard : 1 * (Finset.univ : Finset (Fin k)).card ≤ k := by simp
    refine ((spec_runOnFinset Finset.univ (fun _ => 0)
      (fun i => RWTree.askEval (inp.buyers i) 0 (min 1 (max 0 x)))
      (fun i r => r = (V (inp.buyers i)).val (Set.Icc 0 x)) 1 ?_).mono_post ?_).mono_budget hcard
    · intro i _
      rw [hxc]
      exact RWTree.Spec.askEval (inp.buyers i) le_rfl hx0 hx1
    · rintro row ⟨h1, _⟩ i
      exact h1 i (Finset.mem_univ i)
  have hlist := spec_runOnList B (fun _ _ => 0)
    (fun x =>
      let xc := min 1 (max 0 x)
      runOnFinset Finset.univ (fun _ => 0)
        (fun i => RWTree.askEval (inp.buyers i) 0 xc))
    (fun x row => ∀ i : Fin k, row i = (V (inp.buyers i)).val (Set.Icc 0 x))
    k hone (B.sort (· ≤ ·)) (B.sort_nodup (· ≤ ·))
  have hbud : k * ((B.sort (· ≤ ·)).filter (· ∈ B)).length ≤ k * B.card := by
    calc k * ((B.sort (· ≤ ·)).filter (· ∈ B)).length
        ≤ k * (B.sort (· ≤ ·)).length := Nat.mul_le_mul_left k (List.length_filter_le _ _)
      _ = k * B.card := by rw [Finset.length_sort]
  unfold readBoundaryPrefixes
  refine (hlist.mono_post ?_).mono_budget hbud
  rintro pref ⟨h1, _⟩ x hx i
  exact h1 x ((B.mem_sort (· ≤ ·)).mpr hx) hx i

/-- Finalize any `RoundingState` satisfying `(D : ℝ) * massBound ≤ e` (and `0 ≤ massBound`):
runs one final vertex-freezing step (`≤ D` remaining live cells), assigns each remaining live cell
to a supported color, reads all new boundary prefixes in all `k` measures (`≤ k * st.newBounds.card`
queries), and returns a `MomentRoundingResult` satisfying `inp.ValidResult V e`. -/
private noncomputable def finalizeRoundingState {n k M₀ D : ℕ} {Color : Type}
    [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color)
    (st : RoundingState k M₀ Color) :
    RWTree n (MomentRoundingResult k M₀ Color) :=
  let st₁ := vertexFreezeState inp st
  let roundedLive : List (FrozenEntry k M₀ Color) :=
    st₁.live.map fun le =>
      let c₀ := if hne : le.supp.Nonempty then hne.choose else inp.defaultColor
      { cell := le.cell, origIdx := le.origIdx, color := c₀, pubVal := le.pubVal }
  let allFrozen := st₁.frozen ++ roundedLive
  let atoms : List (OutputAtom M₀ Color) :=
    allFrozen.map fun fe => { cell := fe.cell, origIdx := fe.origIdx, color := fe.color }
  (readBoundaryPrefixes inp st₁.newBounds).map fun pref =>
    { atoms := atoms
      atomVal := fun idx i => (allFrozen.get (idx.cast (List.length_map _))).pubVal i
      newBoundaries := st₁.newBounds
      boundaryPrefixVal := pref }

private lemma spec_finalizeRoundingState {n k M₀ D : ℕ} {Color : Type}
    [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (V : Fin n → CakeValuation)
    {massBound e : ℝ} (hmass_nn : 0 ≤ massBound) (herr_le : (D : ℝ) * massBound ≤ e)
    {st : RoundingState k M₀ Color} (hst : StateValid inp V massBound st) :
    RWTree.Spec V
      (fun res => inp.ValidResult V e res ∧ res.newBoundaries = st.newBounds)
      (k * st.newBounds.card)
      (finalizeRoundingState inp st) := by
  obtain ⟨hst₁, hnb_eq, hlive_len, _, _⟩ := vertexFreezeState_spec inp V hst
  rcases hst₁ with ⟨hfroz₁, hlive₁, hbounds₁, hdisj₁, hunion₁, hmom₁⟩
  set st₁ := vertexFreezeState inp st
  let roundedLive : List (FrozenEntry k M₀ Color) :=
    st₁.live.map fun le =>
      let c₀ := if hne : le.supp.Nonempty then hne.choose else inp.defaultColor
      { cell := le.cell, origIdx := le.origIdx, color := c₀, pubVal := le.pubVal }
  let allFrozen := st₁.frozen ++ roundedLive
  let atoms : List (OutputAtom M₀ Color) :=
    allFrozen.map fun fe => { cell := fe.cell, origIdx := fe.origIdx, color := fe.color }
  have hpref := spec_readBoundaryPrefixes inp V st₁.newBounds hbounds₁
  unfold finalizeRoundingState
  dsimp [RWTree.map]
  have hbud_fin : k * st₁.newBounds.card + 0 ≤ k * st.newBounds.card := by
    rw [hnb_eq]; omega
  refine (hpref.bind (q₂ := 0) fun pref hpref_ok => .pure ?_).mono_budget hbud_fin
  have hallF_valid : ∀ fe ∈ allFrozen,
      fe.cell.Valid ∧
      fe.cell.toSet ⊆ (inp.cells fe.origIdx).toSet ∧
      (fe.cell.a ∈ inp.origEndpoints ∨ fe.cell.a ∈ st₁.newBounds) ∧
      (fe.cell.b ∈ inp.origEndpoints ∨ fe.cell.b ∈ st₁.newBounds) ∧
      (∀ i : Fin k, fe.pubVal i = (V (inp.buyers i)).val fe.cell.toSet) := by
    intro fe hfe
    rcases List.mem_append.mp hfe with h1 | h2
    · exact hfroz₁ fe h1
    · rcases List.mem_map.mp h2 with ⟨le, hle, rfl⟩
      have hl := hlive₁ le hle
      exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.2.2.2.2.1⟩
  have hatoms_cells : atoms.map (·.cell) = stateAllCells st₁ := by
    simp [atoms, allFrozen, roundedLive, stateAllCells, List.map_append, List.map_map,
      Function.comp_def]
  have hatoms_pw : atoms.Pairwise (fun a₁ a₂ => Disjoint a₁.cell.toSet a₂.cell.toSet) := by
    rw [← List.pairwise_map (R := fun C₁ C₂ : ChartCell => Disjoint C₁.toSet C₂.toSet)]
    rwa [hatoms_cells]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hbounds₁, ?_, hpref_ok, ?_⟩, hnb_eq⟩
  · -- 1. `IsCakeBundle (res.piece c)`
    intro c
    refine ⟨(atoms.filter (fun a => a.color = c)).map (fun a => a.cell.toSet), ?_, ?_⟩
    · intro I hI
      rcases List.mem_map.mp hI with ⟨a, ha_flt, rfl⟩
      rcases List.mem_map.mp (List.mem_filter.mp ha_flt).1 with ⟨fe, hfe, rfl⟩
      exact (hallF_valid fe hfe).1.isCakeInterval
    · unfold MomentRoundingResult.piece
      ext x
      simp only [Set.mem_iUnion, List.mem_map]
      exact ⟨fun ⟨a, ha, hx⟩ => ⟨a.cell.toSet, ⟨a, ha, rfl⟩, hx⟩,
        fun ⟨_, ⟨a, ha, rfl⟩, hx⟩ => ⟨a, ha, hx⟩⟩
  · -- 2. `Pairwise Disjoint res.piece`
    intro c₁ c₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    unfold MomentRoundingResult.piece at hx₁ hx₂
    change x ∈ ⋃ a ∈ atoms.filter (fun a => a.color = c₁), a.cell.toSet at hx₁
    change x ∈ ⋃ a ∈ atoms.filter (fun a => a.color = c₂), a.cell.toSet at hx₂
    simp only [Set.mem_iUnion, List.mem_filter, decide_eq_true_eq] at hx₁ hx₂
    rcases hx₁ with ⟨a₁, ⟨ha₁_mem, rfl⟩, hxa₁⟩
    rcases hx₂ with ⟨a₂, ⟨ha₂_mem, hc₂⟩, hxa₂⟩
    obtain ⟨i₁, rfl⟩ := List.mem_iff_get.mp ha₁_mem
    obtain ⟨i₂, rfl⟩ := List.mem_iff_get.mp ha₂_mem
    have hidx_ne : i₁ ≠ i₂ := fun h => hne (by rw [h, hc₂])
    have hdisj_12 : Disjoint (atoms.get i₁).cell.toSet (atoms.get i₂).cell.toSet :=
      list_pairwise_get_ne (fun (_ _ : OutputAtom M₀ Color) (h : Disjoint _ _) => h.symm)
        hatoms_pw i₁ i₂ hidx_ne
    exact Set.disjoint_left.mp hdisj_12 hxa₁ hxa₂
  · -- 3. `(⋃ c, res.piece c) = inp.chartSet`
    have hU : (⋃ c : Color, ⋃ a ∈ atoms.filter (fun a => a.color = c), a.cell.toSet) =
        ⋃ C ∈ stateAllCells st₁, C.toSet := by
      rw [← hatoms_cells]
      ext x
      simp only [Set.mem_iUnion, List.mem_filter, decide_eq_true_eq, List.mem_map]
      constructor
      · rintro ⟨_, a, ⟨ha, rfl⟩, hxa⟩
        exact ⟨a.cell, ⟨a, ha, rfl⟩, hxa⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, hxa⟩
        exact ⟨a.color, a, ⟨ha, rfl⟩, hxa⟩
    exact hU.trans hunion₁
  · -- 4. Atom validity & containment
    intro idx
    change (atoms.get idx).cell.Valid ∧
      (atoms.get idx).cell.toSet ⊆ (inp.cells (atoms.get idx).origIdx).toSet
    let idx' := idx.cast (List.length_map _)
    have hget : atoms.get idx =
        { cell := (allFrozen.get idx').cell
          origIdx := (allFrozen.get idx').origIdx
          color := (allFrozen.get idx').color } := by
      simp [atoms, idx']
    rw [hget]
    have hv := hallF_valid _ (List.get_mem allFrozen idx')
    exact ⟨hv.1, hv.2.1⟩
  · -- 5. Pairwise disjointness of atoms
    intro i₁ i₂ hne
    exact list_pairwise_get_ne (fun (_ _ : OutputAtom M₀ Color) (h : Disjoint _ _) => h.symm)
      hatoms_pw i₁ i₂ hne
  · -- 6. Exact public readings of all atoms
    intro idx i
    let idx' := idx.cast (List.length_map _)
    change (allFrozen.get idx').pubVal i = (V (inp.buyers i)).val (atoms.get idx).cell.toSet
    have hget : (atoms.get idx).cell = (allFrozen.get idx').cell := by
      simp [atoms, idx']
    rw [hget]
    exact (hallF_valid _ (List.get_mem allFrozen idx')).2.2.2.2 i
  · -- 8. Every atom endpoint in `origEndpoints ∪ newBoundaries`
    intro a ha
    rcases List.mem_map.mp ha with ⟨fe, hfe, rfl⟩
    have hv := hallF_valid fe hfe
    exact ⟨hv.2.2.1, hv.2.2.2.1⟩
  · -- 10. Error `≤ e` in all `D` prescribed moment integrals!
    intro r
    let c_r := inp.momentColor r
    let i_r := inp.momentReader r
    let v_r := V (inp.buyers i_r)
    -- Step A: target integral equals `targetMomentVal inp V r`
    have htarget_int :
        inp.rowScale i_r *
          (∫ x in inp.chartSet, (inp.rateFn c_r x * inp.weightFn r x) ∂v_r.measure) =
          targetMomentVal inp V r := by
      rw [setIntegral_rate_mul_weightFn inp v_r c_r r]
      rfl
    -- Step B: rounded piece integral equals sum over `allFrozen`
    let pieceAtoms := atoms.filter (fun a => a.color = c_r)
    have hpiece_eq : (⋃ a ∈ pieceAtoms, a.cell.toSet) ⊆ inp.chartSet := by
      rw [← hunion₁, ← hatoms_cells]
      intro x hx
      simp only [Set.mem_iUnion, pieceAtoms, List.mem_filter, List.mem_map] at hx ⊢
      rcases hx with ⟨a, ⟨ha, _⟩, hxa⟩
      exact ⟨a.cell, ⟨a, ha, rfl⟩, hxa⟩
    have hpiece_meas : MeasurableSet (⋃ a ∈ pieceAtoms, a.cell.toSet) := by
      have hbd : IsCakeBundle (⋃ a ∈ pieceAtoms, a.cell.toSet) := by
        refine ⟨pieceAtoms.map (·.cell.toSet), ?_, by ext; simp⟩
        intro I hI
        rcases List.mem_map.mp hI with ⟨a, ha_flt, rfl⟩
        rcases List.mem_map.mp (List.mem_filter.mp ha_flt).1 with ⟨fe, hfe, rfl⟩
        exact (hallF_valid fe hfe).1.isCakeInterval
      exact hbd.measurableSet
    have hpiece_pw : pieceAtoms.Pairwise (fun a₁ a₂ => Disjoint a₁.cell.toSet a₂.cell.toSet) :=
      hatoms_pw.filter _
    have hpiece_int :
        inp.rowScale i_r *
          (∫ x in (⋃ a ∈ pieceAtoms, a.cell.toSet), inp.weightFn r x ∂v_r.measure) =
        (allFrozen.map (fun fe =>
          if fe.color = c_r then
            inp.rowScale i_r * inp.weightVal r fe.origIdx * v_r.val fe.cell.toSet
          else 0)).sum := by
      rw [setIntegral_weightFn_subset inp v_r r hpiece_meas hpiece_eq]
      -- For each `A : Fin M₀`, `(⋃ a ∈ pieceAtoms, a.cell.toSet) ∩ (inp.cells A).toSet`
      -- is the union over `a ∈ pieceAtoms.filter (fun a => a.origIdx = A)`!
      have hinter_A : ∀ A : Fin M₀,
          v_r.val ((⋃ a ∈ pieceAtoms, a.cell.toSet) ∩ (inp.cells A).toSet) =
            (pieceAtoms.map (fun a =>
              if a.origIdx = A then v_r.val a.cell.toSet else 0)).sum := by
        intro A
        let subA := pieceAtoms.filter (fun a => a.origIdx = A)
        have hset_eq : (⋃ a ∈ pieceAtoms, a.cell.toSet) ∩ (inp.cells A).toSet =
            ⋃ a ∈ subA, a.cell.toSet := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_iUnion, subA, List.mem_filter, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨a, ha_p, hxa⟩, hxA⟩
            rcases List.mem_map.mp (List.mem_filter.mp ha_p).1 with ⟨fe, hfe, rfl⟩
            have hxa' : x ∈ (inp.cells fe.origIdx).toSet := (hallF_valid fe hfe).2.1 hxa
            have horig : fe.origIdx = A := by
              by_contra hne
              exact Set.disjoint_left.mp (inp.hcells_disj hne) hxa' hxA
            exact ⟨_, ⟨ha_p, horig⟩, hxa⟩
          · rintro ⟨a, ⟨ha_p, rfl⟩, hxa⟩
            rcases List.mem_map.mp (List.mem_filter.mp ha_p).1 with ⟨fe, hfe, rfl⟩
            exact ⟨⟨_, ha_p, hxa⟩, (hallF_valid fe hfe).2.1 hxa⟩
        rw [hset_eq, val_list_disjoint_union v_r (fun a => a.cell.toSet) subA
          (fun a ha => by
            rcases List.mem_map.mp (List.mem_filter.mp (List.mem_filter.mp ha).1).1 with ⟨fe, hfe, rfl⟩
            exact (hallF_valid fe hfe).1.measurableSet)
          (hpiece_pw.filter _)]
        have hflt_A : ∀ xs : List (OutputAtom M₀ Color),
            ((xs.filter (fun a => a.origIdx = A)).map (fun a => v_r.val a.cell.toSet)).sum =
              (xs.map (fun a => if a.origIdx = A then v_r.val a.cell.toSet else 0)).sum := by
          intro xs
          induction xs with
          | nil => simp
          | cons hd tl ih =>
              by_cases hA : hd.origIdx = A <;> simp [hA, ih]
        exact hflt_A pieceAtoms
      simp_rw [hinter_A]
      rw [Finset.mul_sum]
      -- Swap `∑ A : Fin M₀` and `List.sum` over `pieceAtoms`, then lift to `allFrozen`!
      have hswap : ∀ xs : List (OutputAtom M₀ Color),
          (∑ A : Fin M₀, inp.rowScale i_r * (inp.weightVal r A *
            (xs.map (fun a => if a.origIdx = A then v_r.val a.cell.toSet else 0)).sum)) =
          (xs.map (fun a => inp.rowScale i_r * inp.weightVal r a.origIdx * v_r.val a.cell.toSet)).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons hd tl ih =>
            simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
            congr 1
            rw [Finset.sum_eq_single hd.origIdx]
            · simp [mul_assoc]
            · intro B _ hB; simp [hB.symm]
            · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hswap pieceAtoms]
      have hflt_sum : ∀ xs : List (OutputAtom M₀ Color),
          ((xs.filter (fun a => a.color = c_r)).map
            (fun a => inp.rowScale i_r * inp.weightVal r a.origIdx * v_r.val a.cell.toSet)).sum =
          (xs.map (fun a =>
            if a.color = c_r then
              inp.rowScale i_r * inp.weightVal r a.origIdx * v_r.val a.cell.toSet
            else 0)).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons hd tl ih =>
            by_cases hc : hd.color = c_r <;> simp [hc, ih]
      dsimp [pieceAtoms, atoms]
      rw [hflt_sum, List.map_map]
      rfl
    -- Step C: subtract `hmom₁ r` so `st₁.frozen` cancels completely, leaving only `st₁.live`!
    change |inp.rowScale i_r *
        (∫ x in (⋃ a ∈ pieceAtoms, a.cell.toSet), inp.weightFn r x ∂v_r.measure) -
      inp.rowScale i_r *
        (∫ x in inp.chartSet, (inp.rateFn c_r x * inp.weightFn r x) ∂v_r.measure)| ≤ e
    rw [hpiece_int, htarget_int, ← hmom₁ r]
    dsimp [allFrozen, roundedLive]
    rw [List.map_append, List.sum_append, List.map_map, add_sub_add_left_eq_sub]
    -- Bound difference across `le ∈ st₁.live` (`st₁.live.length ≤ D`)!
    have hlive_diff : ∀ xs : List (LiveEntry k M₀ Color),
        (∀ le ∈ xs, le ∈ st₁.live) →
        |(xs.map (fun le =>
            let c₀ := if hne : le.supp.Nonempty then hne.choose else inp.defaultColor
            if c₀ = c_r then
              inp.rowScale i_r * inp.weightVal r le.origIdx * v_r.val le.cell.toSet
            else 0)).sum -
         (xs.map (fun le =>
            le.p c_r * inp.rowScale i_r * inp.weightVal r le.origIdx *
              v_r.val le.cell.toSet)).sum| ≤ (xs.length : ℝ) * massBound := by
      intro xs
      induction xs with
      | nil => simp
      | cons le tl ih =>
          intro hmem
          have hle_in : le ∈ st₁.live := hmem le List.mem_cons_self
          have hl := hlive₁ le hle_in
          rcases hl with ⟨_, _, _, _, hne_le, hp_nn, hp_supp, hp_sum, _, hmass_le⟩
          let c₀ : Color := if h : le.supp.Nonempty then h.choose else inp.defaultColor
          have hc₀_mem : c₀ ∈ le.supp := by
            have : c₀ = hne_le.choose := dite_eq_left_of_eq_true (eq_true hne_le)
            rw [this]
            exact hne_le.choose_spec
          have hterm_le :
              |(if c₀ = c_r then
                  inp.rowScale i_r * inp.weightVal r le.origIdx * v_r.val le.cell.toSet
                else 0) -
               (le.p c_r * inp.rowScale i_r * inp.weightVal r le.origIdx *
                  v_r.val le.cell.toSet)| ≤ massBound := by
            by_cases hcr : c_r ∈ le.supp
            · have hact_ir : i_r ∈ activeReaders inp le.supp := by
                simp only [activeReaders, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨r, rfl, hcr⟩
              have hval_le_mass : inp.rowScale i_r * v_r.val le.cell.toSet ≤ massBound :=
                le_trans
                  (Finset.single_le_sum
                    (fun i _ => mul_nonneg (inp.hscale_nn i) ((V (inp.buyers i)).val_nonneg _))
                    hact_ir)
                  hmass_le
              have hp_le1 : le.p c_r ≤ 1 := by
                rw [← hp_sum]
                exact Finset.single_le_sum (fun c _ => hp_nn c) (Finset.mem_univ c_r)
              have hcoef_abs : |(if c₀ = c_r then (1 : ℝ) else 0) - le.p c_r| ≤ 1 := by
                have hp0 := hp_nn c_r
                split_ifs <;> rw [abs_le] <;> constructor <;> linarith
              have hw_mem := inp.hweight_mem r le.origIdx
              have hw_abs : |inp.weightVal r le.origIdx| ≤ 1 := by
                rw [abs_le]; exact ⟨by linarith [hw_mem.1], hw_mem.2⟩
              have hfac :
                  (if c₀ = c_r then
                    inp.rowScale i_r * inp.weightVal r le.origIdx * v_r.val le.cell.toSet
                  else 0) -
                  (le.p c_r * inp.rowScale i_r * inp.weightVal r le.origIdx *
                    v_r.val le.cell.toSet) =
                  ((if c₀ = c_r then (1 : ℝ) else 0) - le.p c_r) *
                    inp.weightVal r le.origIdx *
                    (inp.rowScale i_r * v_r.val le.cell.toSet) := by
                split_ifs <;> ring
              rw [hfac, abs_mul, abs_mul]
              have hnn_val : 0 ≤ inp.rowScale i_r * v_r.val le.cell.toSet :=
                mul_nonneg (inp.hscale_nn i_r) (v_r.val_nonneg _)
              rw [abs_of_nonneg hnn_val]
              have hprod1 :
                  |(if c₀ = c_r then (1 : ℝ) else 0) - le.p c_r| *
                    |inp.weightVal r le.origIdx| ≤ 1 := by
                calc |(if c₀ = c_r then (1 : ℝ) else 0) - le.p c_r| *
                      |inp.weightVal r le.origIdx|
                    ≤ 1 * 1 := mul_le_mul hcoef_abs hw_abs (abs_nonneg _) zero_le_one
                  _ = 1 := one_mul 1
              calc |(if c₀ = c_r then (1 : ℝ) else 0) - le.p c_r| *
                    |inp.weightVal r le.origIdx| *
                    (inp.rowScale i_r * v_r.val le.cell.toSet)
                  ≤ 1 * (inp.rowScale i_r * v_r.val le.cell.toSet) :=
                    mul_le_mul_of_nonneg_right hprod1 hnn_val
                _ ≤ massBound := by linarith
            · have hp0 : le.p c_r = 0 := hp_supp c_r hcr
              have hcne : c₀ ≠ c_r := fun h => hcr (h ▸ hc₀_mem)
              simp [hp0, hcne, hmass_nn]
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have htri : ∀ u₁ v₁ u₂ v₂ : ℝ, |(u₁ + v₁) - (u₂ + v₂)| ≤ |u₁ - u₂| + |v₁ - v₂| := by
            intro u₁ v₁ u₂ v₂
            have hEq : (u₁ + v₁) - (u₂ + v₂) = (u₁ - u₂) + (v₁ - v₂) := by ring
            rw [hEq]
            exact abs_add_le _ _
          have hih := ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
          refine le_trans (htri _ _ _ _) ?_
          calc |(if c₀ = c_r then
                  inp.rowScale i_r * inp.weightVal r le.origIdx * v_r.val le.cell.toSet
                else 0) -
                (le.p c_r * inp.rowScale i_r * inp.weightVal r le.origIdx *
                  v_r.val le.cell.toSet)| + _
              ≤ massBound + (tl.length : ℝ) * massBound := add_le_add hterm_le hih
            _ = ((tl.length + 1 : ℕ) : ℝ) * massBound := by push_cast; ring
    have h1 := hlive_diff st₁.live (fun _ h => h)
    have hlen_real : (st₁.live.length : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hlive_len
    exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right hlen_real hmass_nn) herr_le)

/-! ### General Bound Subroutine (`O(k * D * log(2 * k * D / e))` Queries, Lines 1374 & 1383–1386) -/

/-- Bisect a single `LiveEntry` by weighted median on its active readers (`≤ k` cut queries) and
read the midpoint `[cell.a, x_med]` publicly in **all `k` rows** (`k` eval queries), returning
two child `LiveEntry`s and the midpoint `x_med`. -/
private noncomputable def bisectLiveEntryPublic {n k M₀ D : ℕ} {Color : Type}
    [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color)
    (le : LiveEntry k M₀ Color) :
    RWTree n (ℝ × LiveEntry k M₀ Color × LiveEntry k M₀ Color) :=
  let act := activeReaders inp le.supp
  let w_scaled : Fin k → ℝ := fun i => inp.rowScale i * le.pubVal i
  let posAct : Finset (Fin k) :=
    @Finset.filter (Fin k) (fun i => 0 < w_scaled i) (Classical.decPred _) act
  if hpos : posAct.Nonempty then
    (runOnFinset posAct (fun _ => le.cell.a)
      (fun i => RWTree.askCut (inp.buyers i) le.cell.a (le.pubVal i / 2))).bind fun marks =>
      let j_med := pickWeightedMedianIdx posAct hpos w_scaled marks
      let x_med := min le.cell.b (max le.cell.a (marks j_med))
      (runOnFinset Finset.univ (fun _ => 0)
        (fun i => RWTree.askEval (inp.buyers i) le.cell.a x_med)).map fun evals =>
        let childL : LiveEntry k M₀ Color :=
          { cell := le.cell.splitLeft x_med
            origIdx := le.origIdx
            supp := le.supp
            p := le.p
            pubVal := evals }
        let childR : LiveEntry k M₀ Color :=
          { cell := le.cell.splitRight x_med
            origIdx := le.origIdx
            supp := le.supp
            p := le.p
            pubVal := fun i => le.pubVal i - evals i }
        (x_med, childL, childR)
  else
    let childL : LiveEntry k M₀ Color :=
      { cell := le.cell.splitLeft le.cell.a
        origIdx := le.origIdx
        supp := le.supp
        p := le.p
        pubVal := fun _ => 0 }
    let childR : LiveEntry k M₀ Color :=
      { cell := le.cell.splitRight le.cell.a
        origIdx := le.origIdx
        supp := le.supp
        p := le.p
        pubVal := le.pubVal }
    .pure (le.cell.a, childL, childR)

private lemma spec_bisectLiveEntryPublic {n k M₀ D : ℕ} {Color : Type}
    [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (V : Fin n → CakeValuation)
    {massBound : ℝ} (le : LiveEntry k M₀ Color)
    (hvalid : le.cell.Valid)
    (hpub : ∀ i : Fin k, le.pubVal i = (V (inp.buyers i)).val le.cell.toSet)
    (hmass : activeMass inp V le.supp le.cell ≤ massBound) :
    RWTree.Spec V
      (fun res =>
        let x_med := res.1
        let childL := res.2.1
        let childR := res.2.2
        le.cell.a ≤ x_med ∧ x_med ≤ le.cell.b ∧
        childL.cell = le.cell.splitLeft x_med ∧
        childR.cell = le.cell.splitRight x_med ∧
        childL.origIdx = le.origIdx ∧ childR.origIdx = le.origIdx ∧
        childL.supp = le.supp ∧ childR.supp = le.supp ∧
        childL.p = le.p ∧ childR.p = le.p ∧
        (∀ i : Fin k, childL.pubVal i = (V (inp.buyers i)).val childL.cell.toSet) ∧
        (∀ i : Fin k, childR.pubVal i = (V (inp.buyers i)).val childR.cell.toSet) ∧
        activeMass inp V childL.supp childL.cell ≤ (3 / 4 : ℝ) * massBound ∧
        activeMass inp V childR.supp childR.cell ≤ (3 / 4 : ℝ) * massBound)
      (2 * k)
      (bisectLiveEntryPublic inp le) := by
  let act := activeReaders inp le.supp
  let w_scaled : Fin k → ℝ := fun i => inp.rowScale i * le.pubVal i
  have hw_nn : ∀ i : Fin k, 0 ≤ w_scaled i := fun i => by
    dsimp [w_scaled]; rw [hpub i]
    exact mul_nonneg (inp.hscale_nn i) ((V (inp.buyers i)).val_nonneg _)
  let posAct : Finset (Fin k) :=
    @Finset.filter (Fin k) (fun i => 0 < w_scaled i) (Classical.decPred _) act
  have hmem_pos : ∀ {i}, i ∈ posAct ↔ i ∈ act ∧ 0 < w_scaled i :=
    fun {i} => @Finset.mem_filter (Fin k) (fun i => 0 < w_scaled i) (Classical.decPred _) act i
  have hpos_sub : posAct ⊆ act := fun _ h => (hmem_pos.mp h).1
  have hact_sum : ∑ i ∈ act, w_scaled i = activeMass inp V le.supp le.cell :=
    Finset.sum_congr rfl fun i _ => by dsimp [w_scaled]; rw [hpub i]
  unfold bisectLiveEntryPublic
  by_cases hpos : posAct.Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true hpos)]
    have hcut_spec : ∀ i ∈ posAct,
        RWTree.Spec V
          (fun b => le.cell.a ≤ b ∧ b ≤ le.cell.b ∧
            (V (inp.buyers i)).val (Set.Icc le.cell.a b) = le.pubVal i / 2)
          1 (RWTree.askCut (inp.buyers i) le.cell.a (le.pubVal i / 2)) := by
      intro i hi
      rcases hmem_pos.mp hi with ⟨_, hwi_pos⟩
      have hw_eq : le.pubVal i = (V (inp.buyers i)).val (Set.Icc le.cell.a le.cell.b) := by
        rw [hpub i, ChartCell.val_eq_Icc _ le.cell hvalid.2.1]
      have hw_raw_pos : 0 < le.pubVal i := by
        by_contra hnot; push Not at hnot
        have : w_scaled i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inp.hscale_nn i) hnot
        linarith
      have hsub1 : Set.Icc le.cell.a le.cell.b ⊆ Set.Icc le.cell.a 1 :=
        Set.Icc_subset_Icc_right hvalid.2.2
      have ht1 : le.pubVal i / 2 ≤ (V (inp.buyers i)).val (Set.Icc le.cell.a 1) := by
        have := (V (inp.buyers i)).val_mono hsub1; linarith [hw_eq]
      refine (RWTree.Spec.askCut (inp.buyers i) hvalid.1 (le_trans hvalid.2.1 hvalid.2.2)
        (by linarith) ht1).mono_post ?_
      rintro b ⟨hab, _, hval⟩
      have hxb : b ≤ le.cell.b := by
        by_contra hgt; push Not at hgt
        have hsub2 : Set.Icc le.cell.a le.cell.b ⊆ Set.Icc le.cell.a b :=
          Set.Icc_subset_Icc_right hgt.le
        have := (V (inp.buyers i)).val_mono hsub2
        linarith [hw_eq, hval, hw_raw_pos]
      exact ⟨hab, hxb, hval⟩
    have hbatch_cut := spec_runOnFinset posAct (fun _ => le.cell.a)
      (fun i => RWTree.askCut (inp.buyers i) le.cell.a (le.pubVal i / 2))
      (fun i b => le.cell.a ≤ b ∧ b ≤ le.cell.b ∧
        (V (inp.buyers i)).val (Set.Icc le.cell.a b) = le.pubVal i / 2)
      1 hcut_spec
    have hbud1 : 1 * posAct.card + k ≤ 2 * k := by
      have : posAct.card ≤ k := le_trans (Finset.card_le_univ posAct) (by simp)
      omega
    refine (hbatch_cut.bind fun marks hmarks => ?_).mono_budget hbud1
    rcases hmarks with ⟨hmarks_in, _⟩
    set j_med := pickWeightedMedianIdx posAct hpos w_scaled marks
    rcases pickWeightedMedianIdx_spec posAct hpos w_scaled (fun i _ => hw_nn i) marks with
      ⟨hj_pos, hLe_half, hGe_half⟩
    have hj_b := hmarks_in j_med hj_pos
    set x_med := min le.cell.b (max le.cell.a (marks j_med))
    have hx_eq : x_med = marks j_med := by
      dsimp [x_med]; rw [max_eq_right hj_b.1, min_eq_right hj_b.2.1]
    have hax : le.cell.a ≤ x_med := by linarith [hj_b.1, hx_eq]
    have hxb : x_med ≤ le.cell.b := by linarith [hj_b.2.1, hx_eq]
    have hbatch_eval := spec_runOnFinset (Finset.univ : Finset (Fin k)) (fun _ => 0)
      (fun i => RWTree.askEval (inp.buyers i) le.cell.a x_med)
      (fun i r => r = (V (inp.buyers i)).val (Set.Icc le.cell.a x_med))
      1 (fun i _ => RWTree.Spec.askEval (inp.buyers i) hvalid.1 hax (le_trans hxb hvalid.2.2))
    dsimp [RWTree.map]
    have hbud2 : 1 * (Finset.univ : Finset (Fin k)).card + 0 ≤ k := by simp
    refine (hbatch_eval.bind (q₂ := 0) fun evals hevals => .pure ?_).mono_budget hbud2
    rcases hevals with ⟨hevals_in, _⟩
    have hpubL : ∀ i : Fin k, evals i = (V (inp.buyers i)).val (le.cell.splitLeft x_med).toSet := by
      intro i
      rw [hevals_in i (Finset.mem_univ i), ← ChartCell.val_splitLeft_eq_Icc _ le.cell hax]
    have hpubR : ∀ i : Fin k,
        le.pubVal i - evals i = (V (inp.buyers i)).val (le.cell.splitRight x_med).toSet := by
      intro i
      rw [hpub i, hpubL i]
      have hadd := ChartCell.val_split_add (V (inp.buyers i)) hvalid hax hxb
      linarith
    have hpos_sum : ∑ i ∈ posAct, w_scaled i = ∑ i ∈ act, w_scaled i := by
      refine Finset.sum_subset hpos_sub fun i hi hnot => ?_
      have : ¬ (0 < w_scaled i) := fun hp => hnot (hmem_pos.mpr ⟨hi, hp⟩)
      linarith [hw_nn i]
    have hzero_out : ∀ i ∈ act, i ∉ posAct →
        inp.rowScale i * (V (inp.buyers i)).val (le.cell.splitLeft x_med).toSet = 0 ∧
        inp.rowScale i * (V (inp.buyers i)).val (le.cell.splitRight x_med).toSet = 0 := by
      intro i hi hnot
      have : ¬ (0 < w_scaled i) := fun hp => hnot (hmem_pos.mpr ⟨hi, hp⟩)
      have hw0 : w_scaled i = 0 := le_antisymm (le_of_not_gt this) (hw_nn i)
      have hadd := ChartCell.val_split_add (V (inp.buyers i)) hvalid hax hxb
      have hnnL := mul_nonneg (inp.hscale_nn i)
        ((V (inp.buyers i)).val_nonneg (le.cell.splitLeft x_med).toSet)
      have hnnR := mul_nonneg (inp.hscale_nn i)
        ((V (inp.buyers i)).val_nonneg (le.cell.splitRight x_med).toSet)
      have hsum0 : inp.rowScale i * (V (inp.buyers i)).val (le.cell.splitLeft x_med).toSet +
          inp.rowScale i * (V (inp.buyers i)).val (le.cell.splitRight x_med).toSet = 0 := by
        rw [← mul_add, hadd, ← hpub i]; exact hw0
      exact ⟨by linarith, by linarith⟩
    have hL_mass : activeMass inp V le.supp (le.cell.splitLeft x_med) ≤ (3 / 4 : ℝ) * massBound := by
      unfold activeMass
      rw [← Finset.sum_subset hpos_sub (fun i hi hnot => (hzero_out i hi hnot).1)]
      let GeSet := @Finset.filter (Fin k) (fun i => marks j_med ≤ marks i) (Classical.decPred _) posAct
      let LtSet := @Finset.filter (Fin k) (fun i => marks i < marks j_med) (Classical.decPred _) posAct
      have hmGe : ∀ {i}, i ∈ GeSet ↔ i ∈ posAct ∧ marks j_med ≤ marks i :=
        fun {i} => @Finset.mem_filter (Fin k) _ (Classical.decPred _) posAct i
      have hmLt : ∀ {i}, i ∈ LtSet ↔ i ∈ posAct ∧ marks i < marks j_med :=
        fun {i} => @Finset.mem_filter (Fin k) _ (Classical.decPred _) posAct i
      have hdisj : Disjoint GeSet LtSet := by
        rw [Finset.disjoint_left]; intro i h1 h2; linarith [(hmGe.mp h1).2, (hmLt.mp h2).2]
      have hunion : GeSet ∪ LtSet = posAct := by
        ext i; simp only [Finset.mem_union, hmGe, hmLt]
        exact ⟨fun h => h.elim And.left And.left,
          fun hi => (le_or_gt (marks j_med) (marks i)).imp (fun h => ⟨hi, h⟩) (fun h => ⟨hi, h⟩)⟩
      rw [← hunion, Finset.sum_union hdisj]
      have h1 : ∑ i ∈ GeSet, inp.rowScale i * (V (inp.buyers i)).val (le.cell.splitLeft x_med).toSet ≤
          (∑ i ∈ GeSet, w_scaled i) / 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun i hi => ?_
        rcases hmGe.mp hi with ⟨hip, hmi⟩
        have hmi' : x_med ≤ marks i := by linarith [hx_eq]
        have hsub : Set.Icc le.cell.a x_med ⊆ Set.Icc le.cell.a (marks i) :=
          Set.Icc_subset_Icc_right hmi'
        rw [ChartCell.val_splitLeft_eq_Icc _ le.cell hax]
        have hle := (V (inp.buyers i)).val_mono hsub
        rw [(hmarks_in i hip).2.2] at hle
        have := mul_le_mul_of_nonneg_left hle (inp.hscale_nn i)
        dsimp [w_scaled]; linarith
      have h2 : ∑ i ∈ LtSet, inp.rowScale i * (V (inp.buyers i)).val (le.cell.splitLeft x_med).toSet ≤
          ∑ i ∈ LtSet, w_scaled i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hadd := ChartCell.val_split_add (V (inp.buyers i)) hvalid hax hxb
        have hnnR := (V (inp.buyers i)).val_nonneg (le.cell.splitRight x_med).toSet
        have hle : (V (inp.buyers i)).val (le.cell.splitLeft x_med).toSet ≤ le.pubVal i := by
          rw [hpub i]; linarith
        exact mul_le_mul_of_nonneg_left hle (inp.hscale_nn i)
      have hGe' : ((∑ i ∈ GeSet, w_scaled i) + (∑ i ∈ LtSet, w_scaled i)) / 2 ≤
          ∑ i ∈ GeSet, w_scaled i := by
        rwa [← Finset.sum_union hdisj, hunion]
      have htot : (∑ i ∈ GeSet, w_scaled i) + (∑ i ∈ LtSet, w_scaled i) ≤ massBound := by
        rw [← Finset.sum_union hdisj, hunion, hpos_sum, hact_sum]; exact hmass
      linarith
    have hR_mass : activeMass inp V le.supp (le.cell.splitRight x_med) ≤ (3 / 4 : ℝ) * massBound := by
      unfold activeMass
      rw [← Finset.sum_subset hpos_sub (fun i hi hnot => (hzero_out i hi hnot).2)]
      let LeSet := @Finset.filter (Fin k) (fun i => marks i ≤ marks j_med) (Classical.decPred _) posAct
      let GtSet := @Finset.filter (Fin k) (fun i => marks j_med < marks i) (Classical.decPred _) posAct
      have hmLe : ∀ {i}, i ∈ LeSet ↔ i ∈ posAct ∧ marks i ≤ marks j_med :=
        fun {i} => @Finset.mem_filter (Fin k) _ (Classical.decPred _) posAct i
      have hmGt : ∀ {i}, i ∈ GtSet ↔ i ∈ posAct ∧ marks j_med < marks i :=
        fun {i} => @Finset.mem_filter (Fin k) _ (Classical.decPred _) posAct i
      have hdisj : Disjoint LeSet GtSet := by
        rw [Finset.disjoint_left]; intro i h1 h2; linarith [(hmLe.mp h1).2, (hmGt.mp h2).2]
      have hunion : LeSet ∪ GtSet = posAct := by
        ext i; simp only [Finset.mem_union, hmLe, hmGt]
        exact ⟨fun h => h.elim And.left And.left,
          fun hi => (le_or_gt (marks i) (marks j_med)).imp (fun h => ⟨hi, h⟩) (fun h => ⟨hi, h⟩)⟩
      rw [← hunion, Finset.sum_union hdisj]
      have h1 : ∑ i ∈ LeSet, inp.rowScale i * (V (inp.buyers i)).val (le.cell.splitRight x_med).toSet ≤
          (∑ i ∈ LeSet, w_scaled i) / 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun i hi => ?_
        rcases hmLe.mp hi with ⟨hip, hmi⟩
        have hcut_i := hmarks_in i hip
        rw [ChartCell.val_splitRight_eq_Icc _ le.cell hxb]
        have hright_half : (V (inp.buyers i)).val (Set.Icc (marks i) le.cell.b) = le.pubVal i / 2 := by
          have hadd_i := ChartCell.val_split_add (V (inp.buyers i)) hvalid hcut_i.1 hcut_i.2.1
          rw [ChartCell.val_splitLeft_eq_Icc _ le.cell hcut_i.1,
              ChartCell.val_splitRight_eq_Icc _ le.cell hcut_i.2.1,
              ← hpub i, hcut_i.2.2] at hadd_i
          linarith
        have hmi' : marks i ≤ x_med := by linarith [hx_eq]
        have hsub : Set.Icc x_med le.cell.b ⊆ Set.Icc (marks i) le.cell.b :=
          Set.Icc_subset_Icc_left hmi'
        have hle := (V (inp.buyers i)).val_mono hsub
        rw [hright_half] at hle
        have := mul_le_mul_of_nonneg_left hle (inp.hscale_nn i)
        dsimp [w_scaled]; linarith
      have h2 : ∑ i ∈ GtSet, inp.rowScale i * (V (inp.buyers i)).val (le.cell.splitRight x_med).toSet ≤
          ∑ i ∈ GtSet, w_scaled i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hadd := ChartCell.val_split_add (V (inp.buyers i)) hvalid hax hxb
        have hnnL := (V (inp.buyers i)).val_nonneg (le.cell.splitLeft x_med).toSet
        have hle : (V (inp.buyers i)).val (le.cell.splitRight x_med).toSet ≤ le.pubVal i := by
          rw [hpub i]; linarith
        exact mul_le_mul_of_nonneg_left hle (inp.hscale_nn i)
      have hLe' : ((∑ i ∈ LeSet, w_scaled i) + (∑ i ∈ GtSet, w_scaled i)) / 2 ≤
          ∑ i ∈ LeSet, w_scaled i := by
        rwa [← Finset.sum_union hdisj, hunion]
      have htot : (∑ i ∈ LeSet, w_scaled i) + (∑ i ∈ GtSet, w_scaled i) ≤ massBound := by
        rw [← Finset.sum_union hdisj, hunion, hpos_sum, hact_sum]; exact hmass
      linarith
    exact ⟨hax, hxb, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hpubL, hpubR, hL_mass, hR_mass⟩
  · rw [dite_eq_right_of_eq_false (eq_false hpos)]
    refine .pure ?_
    have hW0 : activeMass inp V le.supp le.cell = 0 := by
      rw [← hact_sum]
      exact Finset.sum_eq_zero fun i hi =>
        le_antisymm (le_of_not_gt fun hp => hpos ⟨i, hmem_pos.mpr ⟨hi, hp⟩⟩) (hw_nn i)
    have hmass_nn : 0 ≤ massBound := by linarith [hW0, hmass]
    have hL0 : (le.cell.splitLeft le.cell.a).toSet = ∅ := by
      simp [ChartCell.splitLeft, ChartCell.toSet]
    have hR0 : (le.cell.splitRight le.cell.a).toSet = le.cell.toSet := by
      rw [ChartCell.splitRight_self_a]
    refine ⟨le_rfl, hvalid.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro i; simp [hL0]
    · intro i; dsimp; rw [hR0, hpub i]
    · unfold activeMass; simp [hL0]; linarith
    · unfold activeMass
      simp only [hR0]
      change activeMass inp V le.supp le.cell ≤ (3 / 4 : ℝ) * massBound
      linarith

/-- Sequentially bisect a list of `LiveEntry`s publicly, returning the concatenated list of child
`LiveEntry`s and the set of newly created midpoints. -/
private noncomputable def bisectLiveListPublic {n k M₀ D : ℕ} {Color : Type}
    [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color) :
    List (LiveEntry k M₀ Color) → RWTree n (Finset ℝ × List (LiveEntry k M₀ Color))
  | [] => .pure (∅, [])
  | le :: rest =>
      letI := Classical.decEq ℝ
      (bisectLiveEntryPublic inp le).bind fun res1 =>
        (bisectLiveListPublic inp rest).map fun res2 =>
          (insert res1.1 res2.1, res1.2.1 :: res1.2.2 :: res2.2)

/-- One full bisection round of the General Bound (line 1374):
vertex-freezes `st` (`≤ D` remaining fractional cells), bisects every remaining fractional cell
once while reading all midpoints in all `k` rows (`≤ 2 * k * D` queries, `≤ D` new boundaries),
and contracts `massBound` by `3 / 4`. -/
private noncomputable def generalBisectRound {n k M₀ D : ℕ} {Color : Type}
    [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color)
    (st : RoundingState k M₀ Color) :
    RWTree n (RoundingState k M₀ Color) :=
  letI := Classical.decEq ℝ
  let st₁ := vertexFreezeState inp st
  (bisectLiveListPublic inp st₁.live).map fun res =>
    { frozen := st₁.frozen
      live := res.2
      newBounds := st₁.newBounds ∪ res.1 }

private lemma spec_generalBisectRound {n k M₀ D : ℕ} {Color : Type}
    [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (V : Fin n → CakeValuation)
    {massBound : ℝ} {st : RoundingState k M₀ Color}
    (hst : StateValid inp V massBound st) :
    RWTree.Spec V
      (fun st' =>
        StateValid inp V ((3 / 4 : ℝ) * massBound) st' ∧
        st'.newBounds.card ≤ st.newBounds.card + D)
      (2 * k * D)
      (generalBisectRound inp st) := by
  classical
  obtain ⟨hst₁, hnb₁, hlen₁, _, _⟩ := vertexFreezeState_spec inp V hst
  rcases hst₁ with ⟨hfroz₁, hlive₁, hbounds₁, hdisj₁, hunion₁, hmom₁⟩
  set st₁ := vertexFreezeState inp st
  -- Prove spec of `bisectLiveListPublic inp xs` by induction on `xs`!
  have hlist_spec :
      ∀ (xs : List (LiveEntry k M₀ Color)),
        (∀ le ∈ xs, le ∈ st₁.live) →
        (xs.map (·.cell)).Pairwise (fun C₁ C₂ => Disjoint C₁.toSet C₂.toSet) →
        RWTree.Spec V
          (fun res =>
            res.1.card ≤ xs.length ∧
            (∀ x ∈ res.1, x ∈ Set.Icc (0 : ℝ) 1) ∧
            (∀ le' ∈ res.2,
              le'.cell.Valid ∧
              le'.cell.toSet ⊆ (inp.cells le'.origIdx).toSet ∧
              (le'.cell.a ∈ inp.origEndpoints ∨ le'.cell.a ∈ st₁.newBounds ∪ res.1) ∧
              (le'.cell.b ∈ inp.origEndpoints ∨ le'.cell.b ∈ st₁.newBounds ∪ res.1) ∧
              le'.supp.Nonempty ∧
              (∀ c, 0 ≤ le'.p c) ∧
              (∀ c, c ∉ le'.supp → le'.p c = 0) ∧
              (∑ c : Color, le'.p c = 1) ∧
              (∀ i : Fin k, le'.pubVal i = (V (inp.buyers i)).val le'.cell.toSet) ∧
              activeMass inp V le'.supp le'.cell ≤ (3 / 4 : ℝ) * massBound) ∧
            (res.2.map (·.cell)).Pairwise (fun C₁ C₂ => Disjoint C₁.toSet C₂.toSet) ∧
            (⋃ C ∈ res.2.map (·.cell), C.toSet) = (⋃ C ∈ xs.map (·.cell), C.toSet) ∧
            (∀ r : Fin D,
              let c_r := inp.momentColor r
              let i_r := inp.momentReader r
              (res.2.map (fun le =>
                le.p c_r * inp.rowScale i_r * inp.weightVal r le.origIdx *
                  (V (inp.buyers i_r)).val le.cell.toSet)).sum =
              (xs.map (fun le =>
                le.p c_r * inp.rowScale i_r * inp.weightVal r le.origIdx *
                  (V (inp.buyers i_r)).val le.cell.toSet)).sum))
          (2 * k * xs.length)
          (bisectLiveListPublic inp xs) := by
    intro xs
    induction xs with
    | nil =>
        intro _ _
        simp only [bisectLiveListPublic, List.length_nil, mul_zero]
        refine .pure ⟨by simp, by simp, fun _ h => False.elim (List.not_mem_nil h),
          List.Pairwise.nil, by simp, fun _ => rfl⟩
    | cons le rest ih =>
        intro hsub hpw
        rcases List.pairwise_cons.mp hpw with ⟨hdisj_le, hpw_rest⟩
        have hle_in := hsub le List.mem_cons_self
        have hl := hlive₁ le hle_in
        have h1 := spec_bisectLiveEntryPublic inp V le hl.1
          hl.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2
        have h2 := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hpw_rest
        dsimp [bisectLiveListPublic, RWTree.map]
        have hbud : 2 * k + (2 * k * rest.length + 0) ≤ 2 * k * (rest.length + 1) := by ring_nf; omega
        refine ((h1.bind fun res1 hr1 => h2.bind (q₂ := 0) fun res2 hr2 => .pure ?_)).mono_budget hbud
        rcases hr1 with ⟨hax, hxb, hcL, hcR, hoL, hoR, hsL, hsR, hpL, hpR, hpubL, hpubR, hmL, hmR⟩
        rcases hr2 with ⟨hcard2, hb2, hvalid2, hpw2, hunion2, hmom2⟩
        set x_med := res1.1
        set cL := res1.2.1
        set cR := res1.2.2
        have hx_icc : x_med ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans hl.1.1 hax, le_trans hxb hl.1.2.2⟩
        have hL_sub : cL.cell.toSet ⊆ le.cell.toSet := by
          rw [hcL, ← le.cell.split_union_eq hax hxb]; exact Set.subset_union_left
        have hR_sub : cR.cell.toSet ⊆ le.cell.toSet := by
          rw [hcR, ← le.cell.split_union_eq hax hxb]; exact Set.subset_union_right
        have hdisj_rest_U : Disjoint le.cell.toSet (⋃ C ∈ rest.map (·.cell), C.toSet) := by
          rw [Set.disjoint_iUnion₂_right]
          exact hdisj_le
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · calc (insert x_med res2.1).card
              ≤ res2.1.card + 1 := Finset.card_insert_le _ _
            _ ≤ rest.length + 1 := Nat.add_le_add_right hcard2 1
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact hx_icc
          · exact hb2 x hx2
        · intro le' hle'
          rcases List.mem_cons.mp hle' with rfl | hle'_1
          · refine ⟨hcL ▸ hl.1.splitLeft hax hxb, hoL ▸ Subset.trans hL_sub hl.2.1, ?_, ?_,
              hsL ▸ hl.2.2.2.2.1, hpL ▸ hl.2.2.2.2.2.1,
              fun c hc => hpL ▸ hl.2.2.2.2.2.2.1 c (hsL ▸ hc),
              hpL ▸ hl.2.2.2.2.2.2.2.1, hpubL, hmL⟩
            · rw [hcL, ChartCell.splitLeft_a]
              exact hl.2.2.1.imp id fun h => Finset.mem_union_left _ h
            · rw [hcL, ChartCell.splitLeft_b]
              exact Or.inr (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
          · rcases List.mem_cons.mp hle'_1 with rfl | hle'_rest
            · refine ⟨hcR ▸ hl.1.splitRight hax hxb, hoR ▸ Subset.trans hR_sub hl.2.1, ?_, ?_,
                hsR ▸ hl.2.2.2.2.1, hpR ▸ hl.2.2.2.2.2.1,
                fun c hc => hpR ▸ hl.2.2.2.2.2.2.1 c (hsR ▸ hc),
                hpR ▸ hl.2.2.2.2.2.2.2.1, hpubR, hmR⟩
              · rw [hcR, ChartCell.splitRight_a]
                exact Or.inr (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
              · rw [hcR, ChartCell.splitRight_b]
                exact hl.2.2.2.1.imp id fun h => Finset.mem_union_left _ h
            · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hvalid2 le' hle'_rest
              refine ⟨g1, g2, ?_, ?_, g5, g6, g7, g8, g9, g10⟩
              · exact g3.imp id fun h => Finset.mem_union.mpr
                  ((Finset.mem_union.mp h).imp id (Finset.mem_insert_of_mem))
              · exact g4.imp id fun h => Finset.mem_union.mpr
                  ((Finset.mem_union.mp h).imp id (Finset.mem_insert_of_mem))
        · simp only [List.map_cons]
          refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, hpw2⟩⟩
          · intro C hC
            rcases List.mem_cons.mp hC with rfl | hC_rest
            · rw [hcL, hcR]; exact le.cell.disjoint_split x_med
            · have hC_sub : C.toSet ⊆ ⋃ C' ∈ res2.2.map (·.cell), C'.toSet :=
                subset_list_biUnion ChartCell.toSet hC_rest
              rw [hunion2] at hC_sub
              exact (hdisj_rest_U.mono_left hL_sub).mono_right hC_sub
          · intro C hC_rest
            have hC_sub : C.toSet ⊆ ⋃ C' ∈ res2.2.map (·.cell), C'.toSet :=
              subset_list_biUnion ChartCell.toSet hC_rest
            rw [hunion2] at hC_sub
            exact (hdisj_rest_U.mono_left hR_sub).mono_right hC_sub
        · simp only [List.map_cons]
          have hU1 : (⋃ C ∈ (cL.cell :: cR.cell :: res2.2.map (·.cell)), C.toSet) =
              (cL.cell.toSet ∪ cR.cell.toSet) ∪ ⋃ C ∈ res2.2.map (·.cell), C.toSet := by
            ext x; simp [or_assoc]
          have hU2 : (⋃ C ∈ (le.cell :: rest.map (·.cell)), C.toSet) =
              le.cell.toSet ∪ ⋃ C ∈ rest.map (·.cell), C.toSet := by
            ext x; simp
          rw [hU1, hcL, hcR, le.cell.split_union_eq hax hxb, hunion2, hU2]
        · intro r
          let c_r := inp.momentColor r
          let i_r := inp.momentReader r
          have hmom2_r :
              (res2.2.map (fun le' =>
                le'.p c_r * inp.rowScale i_r * inp.weightVal r le'.origIdx *
                  (V (inp.buyers i_r)).val le'.cell.toSet)).sum =
              (rest.map (fun le' =>
                le'.p c_r * inp.rowScale i_r * inp.weightVal r le'.origIdx *
                  (V (inp.buyers i_r)).val le'.cell.toSet)).sum := hmom2 r
          dsimp only [c_r, i_r] at hmom2_r ⊢
          simp only [List.map_cons, List.sum_cons]
          rw [hmom2_r, hpL, hpR, hoL, hoR, hcL, hcR]
          have hadd := ChartCell.val_split_add (V (inp.buyers (inp.momentReader r))) hl.1 hax hxb
          rw [← hadd]
          ring
  have hpw_live₁ : (st₁.live.map (·.cell)).Pairwise (fun C₁ C₂ => Disjoint C₁.toSet C₂.toSet) :=
    (List.pairwise_append.mp hdisj₁).2.1
  have hrun := hlist_spec st₁.live (fun _ h => h) hpw_live₁
  unfold generalBisectRound
  dsimp [RWTree.map]
  have hbud_tot : 2 * k * st₁.live.length + 0 ≤ 2 * k * D := by
    have := Nat.mul_le_mul_left (2 * k) hlen₁
    omega
  refine (hrun.bind (q₂ := 0) fun res hres => .pure ?_).mono_budget hbud_tot
  rcases hres with ⟨hcard_res, hb_res, hlive_res, hpw_res, hunion_res, hmom_res⟩
  have hfroz_disj_live :
      ∀ C₁ ∈ st₁.frozen.map (·.cell), ∀ C₂ ∈ res.2.map (·.cell), Disjoint C₁.toSet C₂.toSet := by
    intro C₁ hC₁ C₂ hC₂
    have hdisj_U : Disjoint C₁.toSet (⋃ C ∈ st₁.live.map (·.cell), C.toSet) := by
      rw [Set.disjoint_iUnion₂_right]
      intro C hC
      exact (List.pairwise_append.mp hdisj₁).2.2 C₁ hC₁ C hC
    rw [← hunion_res] at hdisj_U
    exact hdisj_U.mono_right (subset_list_biUnion ChartCell.toSet hC₂)
  refine ⟨⟨?_, hlive_res, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro fe hfe
    obtain ⟨g1, g2, g3, g4, g5⟩ := hfroz₁ fe hfe
    exact ⟨g1, g2, g3.imp id (fun h => Finset.mem_union_left _ h),
      g4.imp id (fun h => Finset.mem_union_left _ h), g5⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact hbounds₁ x h1
    · exact hb_res x h2
  · unfold stateAllCells; dsimp
    exact List.pairwise_append.mpr ⟨(List.pairwise_append.mp hdisj₁).1, hpw_res, hfroz_disj_live⟩
  · change (⋃ C ∈ st₁.frozen.map (·.cell) ++ res.2.map (·.cell), C.toSet) = inp.chartSet
    rw [list_biUnion_append ChartCell.toSet, hunion_res, ← list_biUnion_append ChartCell.toSet]
    exact hunion₁
  · intro r
    dsimp
    rw [hmom_res r]
    exact hmom₁ r
  · rw [← hnb₁]
    calc (st₁.newBounds ∪ res.1).card
        ≤ st₁.newBounds.card + res.1.card := Finset.card_union_le _ _
      _ ≤ st₁.newBounds.card + st₁.live.length := Nat.add_le_add_left hcard_res _
      _ ≤ st₁.newBounds.card + D := Nat.add_le_add_left hlen₁ _

/-- Iterate `T` rounds of `generalBisectRound`. -/
private noncomputable def iterateGeneralRounds {n k M₀ D : ℕ} {Color : Type}
    [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color) :
    ℕ → RoundingState k M₀ Color → RWTree n (RoundingState k M₀ Color)
  | 0, st => .pure st
  | t + 1, st => (generalBisectRound inp st).bind (iterateGeneralRounds inp t)

private lemma spec_iterateGeneralRounds {n k M₀ D : ℕ} {Color : Type}
    [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (V : Fin n → CakeValuation) :
    ∀ (T : ℕ) {massBound : ℝ} {st : RoundingState k M₀ Color},
      StateValid inp V massBound st →
      RWTree.Spec V
        (fun st' =>
          StateValid inp V (((3 / 4 : ℝ) ^ T) * massBound) st' ∧
          st'.newBounds.card ≤ st.newBounds.card + T * D)
        (2 * k * D * T)
        (iterateGeneralRounds inp T st)
  | 0, _, st, hst => by
      simp only [iterateGeneralRounds, pow_zero, one_mul, zero_mul, add_zero, mul_zero]
      exact .pure ⟨hst, le_rfl⟩
  | t + 1, massBound, st, hst => by
      dsimp [iterateGeneralRounds]
      have hbud : 2 * k * D + 2 * k * D * t ≤ 2 * k * D * (t + 1) := by ring_nf; omega
      refine ((spec_generalBisectRound inp V hst).bind fun st₁ hst₁ => ?_).mono_budget hbud
      refine (spec_iterateGeneralRounds inp V t hst₁.1).mono_post ?_
      rintro st' ⟨hv', hcard'⟩
      have hpow : ((3 / 4 : ℝ) ^ t) * ((3 / 4 : ℝ) * massBound) =
          ((3 / 4 : ℝ) ^ (t + 1)) * massBound := by ring
      rw [hpow] at hv'
      refine ⟨hv', ?_⟩
      have hmul : (t + 1) * D = D + t * D := by ring
      omega

/-- Number of bisection rounds `T = 4 * ⌈log(2 * k * D / e)⌉₊` for the general bound. -/
noncomputable def generalRoundingDepth (k D : ℕ) (e : ℝ) : ℕ :=
  4 * ⌈Real.log (2 * (k : ℝ) * (D : ℝ) / e)⌉₊

/-- Elementary exponential bound: for `k, D ≥ 1` and `0 < e < 1`,
`(D : ℝ) * (k : ℝ) * (3 / 4 : ℝ) ^ (generalRoundingDepth k D e) ≤ e`. -/
private lemma mass_after_generalRoundingDepth {k D : ℕ} (hk : 1 ≤ k) (hD : 1 ≤ D)
    {e : ℝ} (he_pos : 0 < e) (_he_lt : e < 1) :
    (D : ℝ) * (k : ℝ) * ((3 / 4 : ℝ) ^ generalRoundingDepth k D e) ≤ e := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkD_pos : (0 : ℝ) < (k : ℝ) * (D : ℝ) := mul_pos hk_pos hD_pos
  set T := generalRoundingDepth k D e
  have h34_exp : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 4 : ℝ))
    linarith
  have hpow_exp : ((3 / 4 : ℝ) ^ T) ≤ Real.exp (-(T : ℝ) / 4) := by
    calc ((3 / 4 : ℝ) ^ T)
        ≤ (Real.exp (-(1 / 4 : ℝ))) ^ T := pow_le_pow_left₀ (by norm_num) h34_exp T
      _ = Real.exp ((T : ℝ) * (-(1 / 4 : ℝ))) := (Real.exp_nat_mul _ T).symm
      _ = Real.exp (-(T : ℝ) / 4) := by ring_nf
  have hT_div4 : Real.log ((k : ℝ) * (D : ℝ) / e) ≤ (T : ℝ) / 4 := by
    have h1 : Real.log ((k : ℝ) * (D : ℝ) / e) ≤ Real.log (2 * (k : ℝ) * (D : ℝ) / e) := by
      refine Real.log_le_log (div_pos hkD_pos he_pos) ?_
      refine div_le_div_of_nonneg_right ?_ he_pos.le
      linarith
    have h2 : Real.log (2 * (k : ℝ) * (D : ℝ) / e) ≤
        (⌈Real.log (2 * (k : ℝ) * (D : ℝ) / e)⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (T : ℝ) / 4 = (⌈Real.log (2 * (k : ℝ) * (D : ℝ) / e)⌉₊ : ℝ) := by
      dsimp [T, generalRoundingDepth]
      push_cast
      ring
    linarith
  have hexp_le : Real.exp (-(T : ℝ) / 4) ≤ e / ((k : ℝ) * (D : ℝ)) := by
    have hneg : -(T : ℝ) / 4 ≤ -Real.log ((k : ℝ) * (D : ℝ) / e) := by linarith
    have hlog_inv : -Real.log ((k : ℝ) * (D : ℝ) / e) = Real.log (e / ((k : ℝ) * (D : ℝ))) := by
      rw [← Real.log_inv, inv_div]
    calc Real.exp (-(T : ℝ) / 4)
        ≤ Real.exp (Real.log (e / ((k : ℝ) * (D : ℝ)))) := by
          rw [← hlog_inv]; exact Real.exp_le_exp.mpr hneg
      _ = e / ((k : ℝ) * (D : ℝ)) := Real.exp_log (div_pos he_pos hkD_pos)
  have hpow_le : ((3 / 4 : ℝ) ^ T) ≤ e / ((k : ℝ) * (D : ℝ)) := le_trans hpow_exp hexp_le
  calc (D : ℝ) * (k : ℝ) * ((3 / 4 : ℝ) ^ T)
      ≤ ((k : ℝ) * (D : ℝ)) * (e / ((k : ℝ) * (D : ℝ))) := by
        rw [mul_comm (D : ℝ) (k : ℝ)]
        exact mul_le_mul_of_nonneg_left hpow_le hkD_pos.le
    _ = e := mul_div_cancel₀ e hkD_pos.ne'

/-- Complete `RWTree` subroutine for the **general bound of Lemma A.5**. -/
noncomputable def roundMomentsGeneral {n k M₀ D : ℕ} {Color : Type}
    [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (e : ℝ) :
    RWTree n (MomentRoundingResult k M₀ Color) :=
  (iterateGeneralRounds inp (generalRoundingDepth k D e) (initRoundingState inp)).bind
    (finalizeRoundingState inp)

/-- Universal constant `C₁ = 12` for the general bound of Lemma A.5. -/
def generalMomentConstant : ℕ := 12

/-- **Lemma A.5 — General Query Bound (`res:A.5`, Appendix A.4, p. 25, lines 1311–1317 & 1374)**:
For any `0 < e < 1`, `roundMomentsGeneral inp e` assigns the recorded chart to pairwise disjoint
`IsCakeBundle` pieces partitioning `inp.chartSet`, with all output cells and newly created public
boundaries read in all `k` participating measures, achieving error `≤ e` in all `D` prescribed
moment integrals using at most `12 * k * D * (1 + ⌈log(2 * k * D / e)⌉₊)` Robertson–Webb queries. -/
theorem preserving_finitely_many_moments_general {n k M₀ D : ℕ} {Color : Type}
    [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color)
    (V : Fin n → CakeValuation) (hcompat : inp.Compatible V)
    {e : ℝ} (he_pos : 0 < e) (he_lt : e < 1) :
    RWTree.Spec V
      (fun res =>
        inp.ValidResult V e res ∧
        res.newBoundaries.card ≤ 4 * D * (1 + ⌈Real.log (2 * (k : ℝ) * (D : ℝ) / e)⌉₊))
      (generalMomentConstant * k * D * (1 + ⌈Real.log (2 * (k : ℝ) * (D : ℝ) / e)⌉₊))
      (roundMomentsGeneral inp e) := by
  set L_ceil := ⌈Real.log (2 * (k : ℝ) * (D : ℝ) / e)⌉₊
  set T := generalRoundingDepth k D e
  have hT_eq : T = 4 * L_ceil := rfl
  have hinit := stateValid_init inp V hcompat
  have hiter := spec_iterateGeneralRounds inp V T hinit
  have hinit_nb : (initRoundingState inp).newBounds.card = 0 := rfl
  rw [hinit_nb, zero_add] at hiter
  unfold roundMomentsGeneral
  have hbud_outer :
      2 * k * D * T + k * (T * D) ≤ generalMomentConstant * k * D * (1 + L_ceil) := by
    dsimp [generalMomentConstant]
    rw [hT_eq]
    have h1 : 2 * k * D * (4 * L_ceil) + k * (4 * L_ceil * D) = 12 * k * D * L_ceil := by ring
    rw [h1]
    exact Nat.mul_le_mul_left (12 * k * D) (Nat.le_add_left L_ceil 1)
  refine (hiter.bind (q₂ := k * (T * D)) fun st_end hst_end => ?_).mono_budget hbud_outer
  rcases hst_end with ⟨hvalid_end, hnb_end⟩
  have hmass_nn : 0 ≤ ((3 / 4 : ℝ) ^ T) * (k : ℝ) :=
    mul_nonneg (pow_nonneg (by norm_num) T) (Nat.cast_nonneg k)
  have herr_le : (D : ℝ) * (((3 / 4 : ℝ) ^ T) * (k : ℝ)) ≤ e := by
    have h := mass_after_generalRoundingDepth inp.k_pos inp.hD_pos he_pos he_lt
    linarith
  have hfin := (spec_finalizeRoundingState inp V hmass_nn herr_le hvalid_end).mono_budget
    (Nat.mul_le_mul_left k hnb_end)
  refine hfin.mono_post ?_
  rintro res ⟨hres_valid, hres_nb⟩
  refine ⟨hres_valid, ?_⟩
  rw [hres_nb]
  calc st_end.newBounds.card
      ≤ T * D := hnb_end
    _ = 4 * D * L_ceil := by rw [hT_eq]; ring
    _ ≤ 4 * D * (1 + L_ceil) := Nat.mul_le_mul_left (4 * D) (Nat.le_add_left L_ceil 1)

/-! ## Part 4: Private Trees, Run Merging, and Lemma A.5 (Log-Free Bound) -/

/-- `cellOf : Fin N → ChartCell` (`1 ≤ N`) is a contiguous ordered subdivision of `C : ChartCell`
if every leaf is valid, leaf `0` starts at `C.a`, leaf `N - 1` ends at `C.b` with right-closure
`C.rc`, and every interior leaf `t` (`t + 1 < N`) is right-open (`rc = false`) with
`(cellOf t).b = (cellOf (t + 1)).a`. -/
private def IsContiguousSubdivision {N : ℕ} (hN : 1 ≤ N) (C : ChartCell)
    (cellOf : Fin N → ChartCell) : Prop :=
  (∀ l : Fin N, (cellOf l).Valid) ∧
  (cellOf ⟨0, hN⟩).a = C.a ∧
  (cellOf ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩).b = C.b ∧
  (cellOf ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩).rc = C.rc ∧
  (∀ (t : ℕ) (ht : t + 1 < N),
    (cellOf ⟨t, Nat.lt_of_succ_lt ht⟩).rc = false ∧
    (cellOf ⟨t, Nat.lt_of_succ_lt ht⟩).b = (cellOf ⟨t + 1, ht⟩).a)

/-- Single `ChartCell` representing the union of leaves `[l₁, l₂]` of a contiguous subdivision. -/
private def mergeLeaves {N : ℕ} (cellOf : Fin N → ChartCell) (l₁ l₂ : Fin N) : ChartCell :=
  ⟨(cellOf l₁).a, (cellOf l₂).b, (cellOf l₂).rc⟩

private lemma contiguous_a_le_a {N : ℕ} {hN : 1 ≤ N} {C : ChartCell}
    {cellOf : Fin N → ChartCell} (hsub : IsContiguousSubdivision hN C cellOf)
    {l₁ l₂ : Fin N} (hle : l₁ ≤ l₂) :
    (cellOf l₁).a ≤ (cellOf l₂).a := by
  rcases hsub with ⟨hval, _, _, _, hadj⟩
  suffices ∀ (d : ℕ) (u₁ u₂ : Fin N), u₂.val = u₁.val + d → (cellOf u₁).a ≤ (cellOf u₂).a from
    this (l₂.val - l₁.val) l₁ l₂ (by have := Fin.le_def.mp hle; omega)
  intro d
  induction d with
  | zero =>
      intro u₁ u₂ heq
      have : u₁ = u₂ := Fin.ext (by omega)
      rw [this]
  | succ d ih =>
      intro u₁ u₂ heq
      have hprev_lt : u₁.val + d < N := by have := u₂.isLt; omega
      let u_prev : Fin N := ⟨u₁.val + d, hprev_lt⟩
      have h1 : (cellOf u₁).a ≤ (cellOf u_prev).a := ih u₁ u_prev rfl
      have h2 : (cellOf u_prev).a ≤ (cellOf u_prev).b := (hval u_prev).2.1
      have hsucc_lt : (u₁.val + d) + 1 < N := by have := u₂.isLt; omega
      have h3 : (cellOf u_prev).b = (cellOf ⟨(u₁.val + d) + 1, hsucc_lt⟩).a :=
        (hadj (u₁.val + d) hsucc_lt).2
      have hu₂_eq : (⟨(u₁.val + d) + 1, hsucc_lt⟩ : Fin N) = u₂ := Fin.ext (by dsimp; omega)
      rw [hu₂_eq] at h3
      linarith

private lemma mergeLeaves_valid {N : ℕ} {hN : 1 ≤ N} {C : ChartCell}
    {cellOf : Fin N → ChartCell} (hsub : IsContiguousSubdivision hN C cellOf)
    {l₁ l₂ : Fin N} (hle : l₁ ≤ l₂) :
    (mergeLeaves cellOf l₁ l₂).Valid := by
  have ha_le_a := contiguous_a_le_a hsub hle
  have hv1 := hsub.1 l₁
  have hv2 := hsub.1 l₂
  exact ⟨hv1.1, le_trans ha_le_a hv2.2.1, hv2.2.2⟩

private lemma mergeLeaves_toSet_and_val {N : ℕ} {hN : 1 ≤ N} {C : ChartCell}
    {cellOf : Fin N → ChartCell} (hsub : IsContiguousSubdivision hN C cellOf) :
    ∀ {l₁ l₂ : Fin N} (_hle : l₁ ≤ l₂),
      (mergeLeaves cellOf l₁ l₂).toSet = (⋃ l ∈ Finset.Icc l₁ l₂, (cellOf l).toSet) ∧
      (∀ v : CakeValuation,
        v.val (mergeLeaves cellOf l₁ l₂).toSet =
          ∑ l ∈ Finset.Icc l₁ l₂, v.val (cellOf l).toSet) := by
  suffices ∀ (d : ℕ) (l₁ l₂ : Fin N), l₂.val = l₁.val + d →
      (mergeLeaves cellOf l₁ l₂).toSet = (⋃ l ∈ Finset.Icc l₁ l₂, (cellOf l).toSet) ∧
      (∀ v : CakeValuation,
        v.val (mergeLeaves cellOf l₁ l₂).toSet =
          ∑ l ∈ Finset.Icc l₁ l₂, v.val (cellOf l).toSet) by
    intro l₁ l₂ hle
    exact this (l₂.val - l₁.val) l₁ l₂ (by have := Fin.le_def.mp hle; omega)
  intro d
  induction d with
  | zero =>
      intro l₁ l₂ heq
      have hEq : l₁ = l₂ := Fin.ext (by omega)
      subst hEq
      have hself : mergeLeaves cellOf l₁ l₁ = cellOf l₁ := by
        unfold mergeLeaves; cases cellOf l₁; rfl
      rw [hself, Finset.Icc_self]
      exact ⟨by simp, fun _ => by simp⟩
  | succ d ih =>
      intro l₁ l₂ heq
      have hprev_lt : l₁.val + d < N := by have := l₂.isLt; omega
      let lp : Fin N := ⟨l₁.val + d, hprev_lt⟩
      obtain ⟨hset_p, hval_p⟩ := ih l₁ lp rfl
      have hl₁_lp : l₁ ≤ lp := Fin.le_def.mpr (by dsimp [lp]; omega)
      have hl₁_l₂ : l₁ ≤ l₂ := Fin.le_def.mpr (by omega)
      have hsucc_lt : (l₁.val + d) + 1 < N := by have := l₂.isLt; omega
      have hadj_p := hsub.2.2.2.2 (l₁.val + d) hsucc_lt
      have hl₂_eq : (⟨(l₁.val + d) + 1, hsucc_lt⟩ : Fin N) = l₂ := Fin.ext (by dsimp; omega)
      have hrc_p : (cellOf lp).rc = false := hadj_p.1
      have hb_p : (cellOf lp).b = (cellOf l₂).a := by
        simpa [lp, hl₂_eq] using hadj_p.2
      -- Notice `mergeLeaves cellOf l₁ lp = (mergeLeaves cellOf l₁ l₂).splitLeft (cellOf l₂).a`
      -- and `cellOf l₂ = (mergeLeaves cellOf l₁ l₂).splitRight (cellOf l₂).a`!
      let M := mergeLeaves cellOf l₁ l₂
      have hM_val : M.Valid := mergeLeaves_valid hsub hl₁_l₂
      have hsplitL : mergeLeaves cellOf l₁ lp = M.splitLeft (cellOf l₂).a := by
        dsimp [mergeLeaves, M, ChartCell.splitLeft]
        rw [hb_p, hrc_p]
      have hsplitR : cellOf l₂ = M.splitRight (cellOf l₂).a := by
        dsimp [M, mergeLeaves, ChartCell.splitRight]
      have hax : M.a ≤ (cellOf l₂).a := contiguous_a_le_a hsub hl₁_l₂
      have hxb : (cellOf l₂).a ≤ M.b := (hsub.1 l₂).2.1
      have hunion_M : (mergeLeaves cellOf l₁ lp).toSet ∪ (cellOf l₂).toSet = M.toSet := by
        have h := M.split_union_eq hax hxb
        rwa [← hsplitL, ← hsplitR] at h
      have hadd_M : ∀ v : CakeValuation,
          v.val (mergeLeaves cellOf l₁ lp).toSet + v.val (cellOf l₂).toSet = v.val M.toSet := by
        intro v
        have h := M.val_split_add v hM_val hax hxb
        rwa [← hsplitL, ← hsplitR] at h
      have hIcc_ins : Finset.Icc l₁ l₂ = insert l₂ (Finset.Icc l₁ lp) := by
        ext u
        simp only [Finset.mem_insert, Finset.mem_Icc, Fin.le_def, lp]
        omega
      have hl₂_not : l₂ ∉ Finset.Icc l₁ lp := by
        simp only [Finset.mem_Icc, Fin.le_def, lp]; omega
      constructor
      · rw [hIcc_ins]
        have hU : (⋃ l ∈ insert l₂ (Finset.Icc l₁ lp), (cellOf l).toSet) =
            (⋃ l ∈ Finset.Icc l₁ lp, (cellOf l).toSet) ∪ (cellOf l₂).toSet := by
          ext x; simp [or_comm]
        rw [hU, ← hset_p, hunion_M]
      · intro v
        rw [hIcc_ins, Finset.sum_insert hl₂_not, ← hval_p v, add_comm]
        exact (hadd_M v).symm

private lemma contiguous_full_merge {N : ℕ} {hN : 1 ≤ N} {C : ChartCell}
    {cellOf : Fin N → ChartCell} (hsub : IsContiguousSubdivision hN C cellOf) :
    mergeLeaves cellOf ⟨0, hN⟩ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = C := by
  dsimp [mergeLeaves]
  rw [hsub.2.1, hsub.2.2.1, hsub.2.2.2.1]

private lemma contiguous_subset_parent {N : ℕ} {hN : 1 ≤ N} {C : ChartCell}
    {cellOf : Fin N → ChartCell} (hsub : IsContiguousSubdivision hN C cellOf)
    {l₁ l₂ : Fin N} (hle : l₁ ≤ l₂) :
    (mergeLeaves cellOf l₁ l₂).toSet ⊆ C.toSet := by
  let l0 : Fin N := ⟨0, hN⟩
  let llast : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have h0_le : l0 ≤ llast := Fin.le_def.mpr (Nat.zero_le _)
  rw [← contiguous_full_merge hsub, (mergeLeaves_toSet_and_val hsub h0_le).1,
      (mergeLeaves_toSet_and_val hsub hle).1]
  intro x hx
  simp only [Set.mem_iUnion, Finset.mem_Icc] at hx ⊢
  rcases hx with ⟨l, _, hxl⟩
  exact ⟨l, ⟨Fin.le_def.mpr (Nat.zero_le _),
    Fin.le_def.mpr (by dsimp [llast]; have := l.isLt; omega)⟩, hxl⟩

private lemma contiguous_leaves_disjoint {N : ℕ} {hN : 1 ≤ N} {C : ChartCell}
    {cellOf : Fin N → ChartCell} (hsub : IsContiguousSubdivision hN C cellOf) :
    Pairwise (fun l₁ l₂ : Fin N => Disjoint (cellOf l₁).toSet (cellOf l₂).toSet) := by
  suffices ∀ (l₁ l₂ : Fin N), l₁ < l₂ → Disjoint (cellOf l₁).toSet (cellOf l₂).toSet by
    intro l₁ l₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact this l₁ l₂ hlt
    · exact (this l₂ l₁ hgt).symm
  intro l₁ l₂ hlt
  have hlt_val : l₁.val < l₂.val := Fin.lt_def.mp hlt
  let lp : Fin N := ⟨l₂.val - 1, by have := l₂.isLt; omega⟩
  have hl0 : (⟨0, hN⟩ : Fin N) ≤ lp := Fin.le_def.mpr (Nat.zero_le _)
  have hl02 : (⟨0, hN⟩ : Fin N) ≤ l₂ := Fin.le_def.mpr (Nat.zero_le _)
  let M := mergeLeaves cellOf ⟨0, hN⟩ l₂
  have hsucc_lt : (l₂.val - 1) + 1 < N := by have := l₂.isLt; omega
  have hadj_p := hsub.2.2.2.2 (l₂.val - 1) hsucc_lt
  have hl₂_eq : (⟨(l₂.val - 1) + 1, hsucc_lt⟩ : Fin N) = l₂ := Fin.ext (by dsimp; omega)
  have hsplitL : mergeLeaves cellOf ⟨0, hN⟩ lp = M.splitLeft (cellOf l₂).a := by
    dsimp [mergeLeaves, M, ChartCell.splitLeft]
    rw [hadj_p.1]
    have hb : (cellOf lp).b = (cellOf l₂).a := by simpa [lp, hl₂_eq] using hadj_p.2
    rw [hb]
  have hsplitR : cellOf l₂ = M.splitRight (cellOf l₂).a := rfl
  have hdisj_M : Disjoint (mergeLeaves cellOf ⟨0, hN⟩ lp).toSet (cellOf l₂).toSet := by
    rw [hsplitL, hsplitR]
    exact M.disjoint_split (cellOf l₂).a
  have hl₁_sub : (cellOf l₁).toSet ⊆ (mergeLeaves cellOf ⟨0, hN⟩ lp).toSet := by
    rw [(mergeLeaves_toSet_and_val hsub hl0).1]
    intro x hx
    refine Set.mem_iUnion₂.mpr ⟨l₁, Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (Nat.zero_le _), ?_⟩, hx⟩
    exact Fin.le_def.mpr (by dsimp [lp]; omega)
  exact hdisj_M.mono_left hl₁_sub

/-- Build a private binary tree of `ℓ` successive weighted-median bisections inside cell `C`
using only the active reader set `act` (`≤ 2 * (2^ℓ - 1) * act.card` queries, lines 1375–1377). -/
private noncomputable def buildPrivateTree {n k : ℕ}
    (buyers : Fin k → Fin n) (rowScale : Fin k → ℝ) (act : Finset (Fin k)) :
    (ℓ : ℕ) → ChartCell → (Fin k → ℝ) → RWTree n (Fin (2 ^ ℓ) → (ChartCell × (Fin k → ℝ)))
  | 0, C, w_raw => .pure (fun _ => (C, w_raw))
  | m + 1, C, w_raw =>
      (weightedMedianBisectAndRead buyers rowScale act C w_raw).bind fun res =>
        let childL := res.2.1
        let childR := res.2.2.1
        let wL := res.2.2.2.1
        let wR := res.2.2.2.2
        (buildPrivateTree buyers rowScale act m childL wL).bind fun leavesL =>
          (buildPrivateTree buyers rowScale act m childR wR).map fun leavesR =>
            have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
            fun l => Fin.addCases leavesL leavesR (l.cast hpow)

private lemma spec_buildPrivateTree {n k : ℕ}
    (V : Fin n → CakeValuation)
    (buyers : Fin k → Fin n) (rowScale : Fin k → ℝ)
    (hscale_nn : ∀ i : Fin k, 0 ≤ rowScale i)
    (act : Finset (Fin k)) :
    ∀ (ℓ : ℕ) (C : ChartCell) (_hC : C.Valid) (w_raw : Fin k → ℝ)
      (_hw : ∀ i ∈ act, w_raw i = (V (buyers i)).val C.toSet),
      RWTree.Spec V
        (fun leaves =>
          IsContiguousSubdivision (Nat.two_pow_pos ℓ) C (fun l => (leaves l).1) ∧
          (∀ (l : Fin (2 ^ ℓ)) (i : Fin k),
            i ∈ act → (leaves l).2 i = (V (buyers i)).val (leaves l).1.toSet) ∧
          (∀ l : Fin (2 ^ ℓ),
            ∑ i ∈ act, rowScale i * (V (buyers i)).val (leaves l).1.toSet ≤
              ((3 / 4 : ℝ) ^ ℓ) * ∑ i ∈ act, rowScale i * w_raw i))
        (2 * (2 ^ ℓ - 1) * act.card)
        (buildPrivateTree buyers rowScale act ℓ C w_raw)
  | 0, C, hC, w_raw, hw => by
      have hbud : 2 * (2 ^ 0 - 1) * act.card = 0 := by simp
      rw [hbud]
      refine .pure ⟨⟨fun _ => hC, rfl, rfl, rfl, fun t ht => by simp at ht⟩, ?_, ?_⟩
      · intro _ i hi; exact hw i hi
      · intro _
        change ∑ i ∈ act, rowScale i * (V (buyers i)).val C.toSet ≤
          ((3 / 4 : ℝ) ^ 0) * ∑ i ∈ act, rowScale i * w_raw i
        rw [pow_zero, one_mul]
        exact le_of_eq (Finset.sum_congr rfl fun i hi => by rw [hw i hi])
  | m + 1, C, hC, w_raw, hw => by
      dsimp [buildPrivateTree]
      have h1 := spec_weightedMedianBisectAndRead V buyers rowScale hscale_nn act C hC w_raw hw
      have hbud :
          2 * act.card + (2 * (2 ^ m - 1) * act.card + (2 * (2 ^ m - 1) * act.card + 0)) ≤
            2 * (2 ^ (m + 1) - 1) * act.card := by
        have hpos : 1 ≤ 2 ^ m := Nat.two_pow_pos m
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        rw [hpow]
        have hsub : 2 * (2 * 2 ^ m - 1) = 2 + 4 * (2 ^ m - 1) := by omega
        exact le_of_eq (calc
          2 * act.card + (2 * (2 ^ m - 1) * act.card + (2 * (2 ^ m - 1) * act.card + 0))
              = (2 + 4 * (2 ^ m - 1)) * act.card := by ring
            _ = 2 * (2 * 2 ^ m - 1) * act.card := by rw [hsub])
      refine (h1.bind fun res hres => ?_).mono_budget hbud
      rcases hres with
        ⟨hax, hxb, hcL, hcR, hL_val, hR_val, _, _, hwL, hwR, hmassL, hmassR⟩
      set childL := res.2.1
      set childR := res.2.2.1
      set wL := res.2.2.2.1
      set wR := res.2.2.2.2
      have ihL := spec_buildPrivateTree V buyers rowScale hscale_nn act m childL hL_val wL hwL
      have ihR := spec_buildPrivateTree V buyers rowScale hscale_nn act m childR hR_val wR hwR
      refine ihL.bind fun leavesL hL => ?_
      dsimp [RWTree.map]
      refine ihR.bind (q₂ := 0) fun leavesR hR => .pure ?_
      rcases hL with ⟨hsubL, hevalL, hcontrL⟩
      rcases hR with ⟨hsubR, hevalR, hcontrR⟩
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      let comb : Fin (2 ^ (m + 1)) → (ChartCell × (Fin k → ℝ)) :=
        fun l => Fin.addCases leavesL leavesR (l.cast hpow)
      change IsContiguousSubdivision (Nat.two_pow_pos (m + 1)) C (fun l => (comb l).1) ∧
        (∀ (l : Fin (2 ^ (m + 1))) (i : Fin k),
          i ∈ act → (comb l).2 i = (V (buyers i)).val (comb l).1.toSet) ∧
        (∀ l : Fin (2 ^ (m + 1)),
          ∑ i ∈ act, rowScale i * (V (buyers i)).val (comb l).1.toSet ≤
            ((3 / 4 : ℝ) ^ (m + 1)) * ∑ i ∈ act, rowScale i * w_raw i)
      have hm_pos : 1 ≤ 2 ^ m := Nat.two_pow_pos m
      have hcomb_left : ∀ u : Fin (2 ^ m),
          comb ⟨u.val, by have := u.isLt; omega⟩ = leavesL u := by
        intro u
        change Fin.addCases leavesL leavesR
          ((⟨u.val, by have := u.isLt; omega⟩ : Fin (2 ^ (m + 1))).cast hpow) = leavesL u
        have hcast : (⟨u.val, by have := u.isLt; omega⟩ : Fin (2 ^ (m + 1))).cast hpow =
            Fin.castAdd (2 ^ m) u := by ext; rfl
        rw [hcast, Fin.addCases_left]
      have hcomb_right : ∀ u : Fin (2 ^ m),
          comb ⟨2 ^ m + u.val, by have := u.isLt; omega⟩ = leavesR u := by
        intro u
        change Fin.addCases leavesL leavesR
          ((⟨2 ^ m + u.val, by have := u.isLt; omega⟩ : Fin (2 ^ (m + 1))).cast hpow) = leavesR u
        have hcast : (⟨2 ^ m + u.val, by have := u.isLt; omega⟩ : Fin (2 ^ (m + 1))).cast hpow =
            Fin.natAdd (2 ^ m) u := by ext; rfl
        rw [hcast, Fin.addCases_right]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro l
        change (comb l).1.Valid
        rcases lt_or_ge l.val (2 ^ m) with hlt | hge
        · have hl_eq : l = ⟨l.val, by have := hlt; omega⟩ := rfl
          rw [hl_eq, hcomb_left ⟨l.val, hlt⟩]
          exact hsubL.1 _
        · let u : Fin (2 ^ m) := ⟨l.val - 2 ^ m, by have := l.isLt; omega⟩
          have hl_eq : l = ⟨2 ^ m + u.val, by have := u.isLt; omega⟩ := Fin.ext (by dsimp [u]; omega)
          rw [hl_eq, hcomb_right u]
          exact hsubR.1 u
      · change (comb ⟨0, _⟩).1.a = C.a
        rw [hcomb_left ⟨0, hm_pos⟩, hsubL.2.1, hcL, ChartCell.splitLeft_a]
      · let ulast : Fin (2 ^ m) := ⟨2 ^ m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
        have hidx : (⟨2 ^ (m + 1) - 1, Nat.sub_lt (Nat.two_pow_pos (m + 1)) Nat.one_pos⟩ :
            Fin (2 ^ (m + 1))) = ⟨2 ^ m + ulast.val, by have := ulast.isLt; omega⟩ :=
          Fin.ext (by dsimp [ulast]; omega)
        change (comb ⟨2 ^ (m + 1) - 1, _⟩).1.b = C.b
        rw [hidx, hcomb_right ulast, hsubR.2.2.1, hcR, ChartCell.splitRight_b]
      · let ulast : Fin (2 ^ m) := ⟨2 ^ m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
        have hidx : (⟨2 ^ (m + 1) - 1, Nat.sub_lt (Nat.two_pow_pos (m + 1)) Nat.one_pos⟩ :
            Fin (2 ^ (m + 1))) = ⟨2 ^ m + ulast.val, by have := ulast.isLt; omega⟩ :=
          Fin.ext (by dsimp [ulast]; omega)
        change (comb ⟨2 ^ (m + 1) - 1, _⟩).1.rc = C.rc
        rw [hidx, hcomb_right ulast, hsubR.2.2.2.1, hcR, ChartCell.splitRight_rc]
      · intro t ht
        change (comb ⟨t, _⟩).1.rc = false ∧ (comb ⟨t, _⟩).1.b = (comb ⟨t + 1, ht⟩).1.a
        rcases lt_trichotomy (t + 1) (2 ^ m) with hlt | heq | hgt
        · rw [hcomb_left ⟨t, Nat.lt_of_succ_lt hlt⟩, hcomb_left ⟨t + 1, hlt⟩]
          exact hsubL.2.2.2.2 t hlt
        · -- Seam `t = 2^m - 1`, `t + 1 = 2^m`
          let ulast : Fin (2 ^ m) := ⟨2 ^ m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
          have ht1 : (⟨t, Nat.lt_of_succ_lt ht⟩ : Fin (2 ^ (m + 1))) =
              ⟨ulast.val, by have := ulast.isLt; omega⟩ := Fin.ext (by dsimp [ulast]; omega)
          have ht2 : (⟨t + 1, ht⟩ : Fin (2 ^ (m + 1))) =
              ⟨2 ^ m + (⟨0, hm_pos⟩ : Fin (2 ^ m)).val, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [ht1, hcomb_left ulast, ht2, hcomb_right ⟨0, hm_pos⟩,
              hsubL.2.2.2.1, hsubL.2.2.1, hsubR.2.1, hcL, hcR]
          exact ⟨rfl, rfl⟩
        · have hs_lt : (t - 2 ^ m) + 1 < 2 ^ m := by omega
          let u1 : Fin (2 ^ m) := ⟨t - 2 ^ m, Nat.lt_of_succ_lt hs_lt⟩
          let u2 : Fin (2 ^ m) := ⟨(t - 2 ^ m) + 1, hs_lt⟩
          have ht1 : (⟨t, Nat.lt_of_succ_lt ht⟩ : Fin (2 ^ (m + 1))) =
              ⟨2 ^ m + u1.val, by have := u1.isLt; omega⟩ := Fin.ext (by dsimp [u1]; omega)
          have ht2 : (⟨t + 1, ht⟩ : Fin (2 ^ (m + 1))) =
              ⟨2 ^ m + u2.val, by have := u2.isLt; omega⟩ := Fin.ext (by dsimp [u2]; omega)
          rw [ht1, hcomb_right u1, ht2, hcomb_right u2]
          exact hsubR.2.2.2.2 (t - 2 ^ m) hs_lt
      · intro l i hi
        rcases lt_or_ge l.val (2 ^ m) with hlt | hge
        · have hl_eq : l = ⟨l.val, l.isLt⟩ := rfl
          rw [hl_eq, hcomb_left ⟨l.val, hlt⟩]
          exact hevalL _ i hi
        · let u : Fin (2 ^ m) := ⟨l.val - 2 ^ m, by have := l.isLt; omega⟩
          have hl_eq : l = ⟨2 ^ m + u.val, by have := u.isLt; omega⟩ := Fin.ext (by dsimp [u]; omega)
          rw [hl_eq, hcomb_right u]
          exact hevalR u i hi
      · intro l
        rcases lt_or_ge l.val (2 ^ m) with hlt | hge
        · have hl_eq : l = ⟨l.val, l.isLt⟩ := rfl
          rw [hl_eq, hcomb_left ⟨l.val, hlt⟩]
          have hwL_sum : ∑ i ∈ act, rowScale i * wL i =
              ∑ i ∈ act, rowScale i * (V (buyers i)).val childL.toSet :=
            Finset.sum_congr rfl fun i hi => by rw [hwL i hi]
          calc ∑ i ∈ act, rowScale i * (V (buyers i)).val (leavesL ⟨l.val, hlt⟩).1.toSet
              ≤ ((3 / 4 : ℝ) ^ m) * ∑ i ∈ act, rowScale i * wL i := hcontrL _
            _ ≤ ((3 / 4 : ℝ) ^ m) * ((3 / 4 : ℝ) * ∑ i ∈ act, rowScale i * w_raw i) := by
                rw [hwL_sum]
                exact mul_le_mul_of_nonneg_left hmassL (pow_nonneg (by norm_num) m)
            _ = ((3 / 4 : ℝ) ^ (m + 1)) * ∑ i ∈ act, rowScale i * w_raw i := by ring
        · let u : Fin (2 ^ m) := ⟨l.val - 2 ^ m, by have := l.isLt; omega⟩
          have hl_eq : l = ⟨2 ^ m + u.val, by have := u.isLt; omega⟩ := Fin.ext (by dsimp [u]; omega)
          rw [hl_eq, hcomb_right u]
          have hwR_sum : ∑ i ∈ act, rowScale i * wR i =
              ∑ i ∈ act, rowScale i * (V (buyers i)).val childR.toSet :=
            Finset.sum_congr rfl fun i hi => by rw [hwR i hi]
          calc ∑ i ∈ act, rowScale i * (V (buyers i)).val (leavesR u).1.toSet
              ≤ ((3 / 4 : ℝ) ^ m) * ∑ i ∈ act, rowScale i * wR i := hcontrR u
            _ ≤ ((3 / 4 : ℝ) ^ m) * ((3 / 4 : ℝ) * ∑ i ∈ act, rowScale i * w_raw i) := by
                rw [hwR_sum]
                exact mul_le_mul_of_nonneg_left hmassR (pow_nonneg (by norm_num) m)
            _ = ((3 / 4 : ℝ) ^ (m + 1)) * ∑ i ∈ act, rowScale i * w_raw i := by ring

/-! ### Partitioning `Fin N` into Marked Singletons and Maximal Unmarked Runs -/

private structure LeafSeg (N : ℕ) where
  l₁ : Fin N
  l₂ : Fin N
  hle : l₁ ≤ l₂
  markedSeg : Bool

private def LeafSeg.succ {m : ℕ} (s : LeafSeg m) : LeafSeg (m + 1) :=
  ⟨s.l₁.succ, s.l₂.succ, Fin.succ_le_succ_iff.mpr s.hle, s.markedSeg⟩

private def decomposeRuns : (N : ℕ) → (Fin N → Bool) → List (LeafSeg N)
  | 0, _ => []
  | m + 1, isM =>
      let rest := decomposeRuns m (fun i => isM i.succ)
      if isM 0 then
        ⟨0, 0, le_rfl, true⟩ :: rest.map LeafSeg.succ
      else
        match rest with
        | [] => [⟨0, 0, le_rfl, false⟩]
        | hd :: tl =>
            if hd.markedSeg then
              ⟨0, 0, le_rfl, false⟩ :: (hd :: tl).map LeafSeg.succ
            else
              ⟨0, hd.l₂.succ, Fin.zero_le _, false⟩ :: tl.map LeafSeg.succ

private def startsWithUnmarked {N : ℕ} : List (LeafSeg N) → Bool
  | [] => false
  | hd :: _ => !hd.markedSeg

private lemma decomposeRuns_spec :
    ∀ (N : ℕ) (isM : Fin N → Bool),
      let segs := decomposeRuns N isM
      let mCnt := (Finset.univ.filter (fun l : Fin N => isM l = true)).card
      (∀ hd tl, segs = hd :: tl → hd.l₁.val = 0) ∧
      (∀ s ∈ segs,
        (s.markedSeg = true → s.l₁ = s.l₂ ∧ isM s.l₁ = true) ∧
        (s.markedSeg = false → ∀ l ∈ Finset.Icc s.l₁ s.l₂, isM l = false) ∧
        (s.l₁.val = 0 ∨ isM s.l₁ = true ∨ ∃ lp : Fin N, isM lp = true ∧ lp.val + 1 = s.l₁.val) ∧
        (s.l₂.val + 1 = N ∨ isM s.l₂ = true ∨ ∃ ln : Fin N, isM ln = true ∧ s.l₂.val + 1 = ln.val)) ∧
      segs.Pairwise (fun s₁ s₂ => Disjoint (Finset.Icc s₁.l₁ s₁.l₂) (Finset.Icc s₂.l₁ s₂.l₂)) ∧
      (∀ l : Fin N, ∃ s ∈ segs, l ∈ Finset.Icc s.l₁ s.l₂) ∧
      (segs.filter (·.markedSeg)).length = mCnt ∧
      (segs.filter (!·.markedSeg)).length ≤ mCnt + (if startsWithUnmarked segs then 1 else 0)
  | 0, _ => by
      refine ⟨fun _ _ h => by simp [decomposeRuns] at h,
        fun _ h => False.elim (List.not_mem_nil h),
        List.Pairwise.nil, fun l => Fin.elim0 l, by simp [decomposeRuns], by simp [decomposeRuns, startsWithUnmarked]⟩
  | m + 1, isM => by
      let isM' : Fin m → Bool := fun i => isM i.succ
      obtain ⟨hhead', hseg', hpw', hcov', hmcnt', hucnt'⟩ := decomposeRuns_spec m isM'
      set rest := decomposeRuns m isM'
      set mCnt' := (Finset.univ.filter (fun l : Fin m => isM' l = true)).card
      have hmCnt_split :
          (Finset.univ.filter (fun l : Fin (m + 1) => isM l = true)).card =
            (if isM 0 = true then 1 else 0) + mCnt' := by
        rw [Finset.card_filter, Fin.sum_univ_succ]
        congr 1
        dsimp [mCnt', isM']
        rw [Finset.card_filter]
      -- Lifting helper for segments in `rest.map LeafSeg.succ`
      have hsucc_disj : ∀ s₁ s₂ : LeafSeg m,
          Disjoint (Finset.Icc s₁.l₁ s₁.l₂) (Finset.Icc s₂.l₁ s₂.l₂) →
          Disjoint (Finset.Icc s₁.succ.l₁ s₁.succ.l₂) (Finset.Icc s₂.succ.l₁ s₂.succ.l₂) := by
        intro s₁ s₂ hdisj
        rw [Finset.disjoint_left]
        intro u
        refine Fin.cases ?_ (fun v => ?_) u
        · intro hu1 _
          have hle : s₁.l₁.val + 1 ≤ 0 := Fin.le_def.mp (Finset.mem_Icc.mp hu1).1
          omega
        · intro hu1 hu2
          have hv1 : v ∈ Finset.Icc s₁.l₁ s₁.l₂ := by
            rcases Finset.mem_Icc.mp hu1 with ⟨h1, h2⟩
            exact Finset.mem_Icc.mpr ⟨Fin.succ_le_succ_iff.mp h1, Fin.succ_le_succ_iff.mp h2⟩
          have hv2 : v ∈ Finset.Icc s₂.l₁ s₂.l₂ := by
            rcases Finset.mem_Icc.mp hu2 with ⟨h1, h2⟩
            exact Finset.mem_Icc.mpr ⟨Fin.succ_le_succ_iff.mp h1, Fin.succ_le_succ_iff.mp h2⟩
          exact Finset.disjoint_left.mp hdisj hv1 hv2
      have hzero_disj_succ : ∀ s : LeafSeg m,
          Disjoint (Finset.Icc (0 : Fin (m + 1)) 0) (Finset.Icc s.succ.l₁ s.succ.l₂) := by
        intro s
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        have hu0 : u = 0 := by simpa using hu1
        subst hu0
        have hle : s.l₁.val + 1 ≤ 0 := Fin.le_def.mp (Finset.mem_Icc.mp hu2).1
        omega
      have hright_lift : ∀ s ∈ rest,
          s.succ.l₂.val + 1 = m + 1 ∨ isM s.succ.l₂ = true ∨
            ∃ ln : Fin (m + 1), isM ln = true ∧ s.succ.l₂.val + 1 = ln.val := by
        intro s hs
        rcases (hseg' s hs).2.2.2 with hr1 | hr2 | ⟨ln', hln1, hln2⟩
        · exact Or.inl (by dsimp [LeafSeg.succ]; omega)
        · exact Or.inr (Or.inl hr2)
        · exact Or.inr (Or.inr ⟨ln'.succ, hln1, by dsimp [LeafSeg.succ]; omega⟩)
      by_cases h0 : isM 0 = true
      · -- Case 1: `isM 0 = true`
        have hsegs_eq : decomposeRuns (m + 1) isM =
            ⟨0, 0, le_rfl, true⟩ :: rest.map LeafSeg.succ := by
          simp [decomposeRuns, h0, rest, isM']
        dsimp only []
        rw [hsegs_eq]
        refine ⟨fun _ _ h => by injection h with h1 _; rw [← h1]; rfl, ?_, ?_, ?_, ?_, ?_⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs_map
          · refine ⟨fun _ => ⟨rfl, h0⟩, fun h => Bool.noConfusion h,
              Or.inl rfl, Or.inr (Or.inl h0)⟩
          · rcases List.mem_map.mp hs_map with ⟨s', hs', rfl⟩
            rcases hseg' s' hs' with ⟨hm', hu', hl', _⟩
            refine ⟨?_, ?_, ?_, hright_lift s' hs'⟩
            · intro hms; rcases hm' hms with ⟨heq, his⟩
              exact ⟨congrArg Fin.succ heq, his⟩
            · intro hus l
              refine Fin.cases ?_ (fun v hv => hu' hus v ?_) l
              · intro hmem
                have hle : s'.l₁.val + 1 ≤ 0 := Fin.le_def.mp (Finset.mem_Icc.mp hmem).1
                omega
              · rcases Finset.mem_Icc.mp hv with ⟨h1, h2⟩
                exact Finset.mem_Icc.mpr ⟨Fin.succ_le_succ_iff.mp h1, Fin.succ_le_succ_iff.mp h2⟩
            · rcases hl' with hl0 | hlm | ⟨lp', hlp1, hlp2⟩
              · exact Or.inr (Or.inr ⟨0, h0, by dsimp [LeafSeg.succ]; omega⟩)
              · exact Or.inr (Or.inl hlm)
              · exact Or.inr (Or.inr ⟨lp'.succ, hlp1, by dsimp [LeafSeg.succ]; omega⟩)
        · refine List.pairwise_cons.mpr
            ⟨?_, List.pairwise_map.mpr (hpw'.imp (fun {_ _} h => hsucc_disj _ _ h))⟩
          intro s hs_map
          rcases List.mem_map.mp hs_map with ⟨s', _, rfl⟩
          exact hzero_disj_succ s'
        · intro l
          refine Fin.cases ?_ (fun v => ?_) l
          · exact ⟨⟨0, 0, le_rfl, true⟩, List.mem_cons_self, by simp⟩
          · obtain ⟨s', hs', hv⟩ := hcov' v
            refine ⟨s'.succ, List.mem_cons_of_mem _ (List.mem_map_of_mem hs'), ?_⟩
            rcases Finset.mem_Icc.mp hv with ⟨h1, h2⟩
            exact Finset.mem_Icc.mpr ⟨Fin.succ_le_succ_iff.mpr h1, Fin.succ_le_succ_iff.mpr h2⟩
        · rw [hmCnt_split]
          simp only [h0, ↓reduceIte]
          rw [List.filter_cons_of_pos rfl, List.length_cons, List.filter_map]
          have : (LeafSeg.markedSeg ∘ @LeafSeg.succ m) = LeafSeg.markedSeg := rfl
          rw [this, List.length_map, hmcnt']
          omega
        · rw [hmCnt_split]
          simp only [h0, ↓reduceIte, startsWithUnmarked, Bool.not_true, Bool.false_eq_true]
          rw [List.filter_cons_of_neg (by simp), List.filter_map]
          have : ((fun x : LeafSeg (m + 1) => !x.markedSeg) ∘ @LeafSeg.succ m) =
              fun x : LeafSeg m => !x.markedSeg := rfl
          rw [this, List.length_map]
          cases hsw : startsWithUnmarked rest <;>
            simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hucnt' <;> omega
      · -- Case 2: `isM 0 = false`
        have h0f : isM 0 = false := Bool.eq_false_iff.mpr h0
        cases hrest : rest with
        | nil =>
            have hm0 : m = 0 := by
              by_contra hne
              have hm_pos : 0 < m := Nat.pos_of_ne_zero hne
              obtain ⟨s', hs', _⟩ := hcov' ⟨0, hm_pos⟩
              rw [hrest] at hs'
              exact List.not_mem_nil hs'
            have hsegs_eq : decomposeRuns (m + 1) isM = [⟨0, 0, le_rfl, false⟩] := by
              simp [decomposeRuns, h0f, hrest, rest, isM']
            dsimp only []
            rw [hsegs_eq]
            refine ⟨fun _ _ h => by injection h with h1 _; rw [← h1]; rfl, ?_, ?_, ?_, ?_, ?_⟩
            · intro s hs
              rcases List.mem_singleton.mp hs with rfl
              refine ⟨fun h => Bool.noConfusion h, ?_, Or.inl rfl, Or.inl (by dsimp; omega)⟩
              intro _ l _
              have hl0 : l = 0 := Fin.ext (by have := l.isLt; omega)
              rw [hl0]; exact h0f
            · exact List.pairwise_singleton _ _
            · intro l
              have hl0 : l = 0 := Fin.ext (by have := l.isLt; omega)
              subst hl0
              exact ⟨⟨0, 0, le_rfl, false⟩, List.mem_singleton_self _, by simp⟩
            · rw [hmCnt_split]
              simp only [h0f, Bool.false_eq_true, ↓reduceIte, zero_add]
              have hmc0 : mCnt' = 0 := by rw [← hmcnt', hrest]; rfl
              simp [hmc0]
            · rw [hmCnt_split]
              simp only [h0f, Bool.false_eq_true, ↓reduceIte, zero_add, startsWithUnmarked,
                Bool.not_false]
              simp
        | cons hd tl =>
            have hhd_0 : hd.l₁.val = 0 := hhead' hd tl hrest
            have hhd_in : hd ∈ rest := hrest ▸ List.mem_cons_self
            have htl_l₁_pos : ∀ s' ∈ tl, 0 < s'.l₁.val := by
              intro s' hs'
              have hpw_cons := hrest ▸ hpw'
              have hdisj := (List.pairwise_cons.mp hpw_cons).1 s' hs'
              by_contra hnot
              have hm_pos : 0 < m := Nat.zero_lt_of_lt hd.l₁.isLt
              have hs'0 : s'.l₁ = ⟨0, hm_pos⟩ := Fin.ext (by dsimp; omega)
              have hhd0 : hd.l₁ = ⟨0, hm_pos⟩ := Fin.ext hhd_0
              have hmem1 : (⟨0, hm_pos⟩ : Fin m) ∈ Finset.Icc hd.l₁ hd.l₂ :=
                Finset.mem_Icc.mpr ⟨by rw [hhd0], hhd0 ▸ hd.hle⟩
              have hmem2 : (⟨0, hm_pos⟩ : Fin m) ∈ Finset.Icc s'.l₁ s'.l₂ :=
                Finset.mem_Icc.mpr ⟨by rw [hs'0], hs'0 ▸ s'.hle⟩
              exact Finset.disjoint_left.mp hdisj hmem1 hmem2
            by_cases hhd_m : hd.markedSeg = true
            · -- Subcase 2a: `isM 0 = false` and `hd.markedSeg = true`
              have hsegs_eq : decomposeRuns (m + 1) isM =
                  ⟨0, 0, le_rfl, false⟩ :: (hd :: tl).map LeafSeg.succ := by
                simp [decomposeRuns, h0f, hrest, hhd_m, rest, isM']
              dsimp only []
              rw [hsegs_eq]
              have hisM_1 : isM hd.l₁.succ = true := ((hseg' hd hhd_in).1 hhd_m).2
              refine ⟨fun _ _ h => by injection h with h1 _; rw [← h1]; rfl, ?_, ?_, ?_, ?_, ?_⟩
              · intro s hs
                rcases List.mem_cons.mp hs with rfl | hs_map
                · refine ⟨fun h => Bool.noConfusion h, ?_, Or.inl rfl,
                    Or.inr (Or.inr ⟨hd.l₁.succ, hisM_1, by simp [hhd_0]⟩)⟩
                  intro _ l hl_mem
                  have hl0 : l = 0 := by simpa using hl_mem
                  rw [hl0]; exact h0f
                · rcases List.mem_map.mp hs_map with ⟨s', hs', rfl⟩
                  have hs'_rest : s' ∈ rest := hrest ▸ hs'
                  rcases hseg' s' hs'_rest with ⟨hm', hu', hl', _⟩
                  refine ⟨?_, ?_, ?_, hright_lift s' hs'_rest⟩
                  · intro hms; rcases hm' hms with ⟨heq, his⟩
                    exact ⟨congrArg Fin.succ heq, his⟩
                  · intro hus l
                    refine Fin.cases ?_ (fun v hv => hu' hus v ?_) l
                    · intro hmem
                      have hle : s'.l₁.val + 1 ≤ 0 := Fin.le_def.mp (Finset.mem_Icc.mp hmem).1
                      omega
                    · rcases Finset.mem_Icc.mp hv with ⟨h1, h2⟩
                      exact Finset.mem_Icc.mpr ⟨Fin.succ_le_succ_iff.mp h1, Fin.succ_le_succ_iff.mp h2⟩
                  · rcases List.mem_cons.mp hs' with rfl | hs'_tl
                    · exact Or.inr (Or.inl hisM_1)
                    · have hpos_s' := htl_l₁_pos s' hs'_tl
                      rcases hl' with hl0 | hlm | ⟨lp', hlp1, hlp2⟩
                      · omega
                      · exact Or.inr (Or.inl hlm)
                      · exact Or.inr (Or.inr ⟨lp'.succ, hlp1, by dsimp [LeafSeg.succ]; omega⟩)
              · rw [← hrest]
                refine List.pairwise_cons.mpr
                  ⟨?_, List.pairwise_map.mpr (hpw'.imp (fun {_ _} h => hsucc_disj _ _ h))⟩
                intro s hs_map
                rcases List.mem_map.mp hs_map with ⟨s', _, rfl⟩
                exact hzero_disj_succ s'
              · intro l
                refine Fin.cases ?_ (fun v => ?_) l
                · exact ⟨⟨0, 0, le_rfl, false⟩, List.mem_cons_self, by simp⟩
                · obtain ⟨s', hs', hv⟩ := hcov' v
                  rw [hrest] at hs'
                  refine ⟨s'.succ, List.mem_cons_of_mem _ (List.mem_map_of_mem hs'), ?_⟩
                  rcases Finset.mem_Icc.mp hv with ⟨h1, h2⟩
                  exact Finset.mem_Icc.mpr ⟨Fin.succ_le_succ_iff.mpr h1, Fin.succ_le_succ_iff.mpr h2⟩
              · rw [hmCnt_split]
                simp only [h0f, Bool.false_eq_true, ↓reduceIte, zero_add]
                rw [← hrest, List.filter_cons_of_neg (by simp), List.filter_map]
                have : (LeafSeg.markedSeg ∘ @LeafSeg.succ m) = LeafSeg.markedSeg := rfl
                rw [this, List.length_map, hmcnt']
              · rw [hmCnt_split]
                simp only [h0f, Bool.false_eq_true, ↓reduceIte, zero_add, startsWithUnmarked,
                  Bool.not_false]
                have hucnt_cons : ((hd :: tl).filter (!·.markedSeg)).length ≤ mCnt' := by
                  have hstart_f : startsWithUnmarked (hd :: tl) = false := by
                    simp [startsWithUnmarked, hhd_m]
                  rw [hrest, hstart_f] at hucnt'
                  simpa using hucnt'
                rw [List.filter_cons_of_pos rfl, List.length_cons, List.filter_map]
                have : ((fun x : LeafSeg (m + 1) => !x.markedSeg) ∘ @LeafSeg.succ m) =
                    fun x : LeafSeg m => !x.markedSeg := rfl
                rw [this, List.length_map]
                omega
            · -- Subcase 2b: `isM 0 = false` and `hd.markedSeg = false` (merge `0` into `hd`!)
              have hhd_f : hd.markedSeg = false := Bool.eq_false_iff.mpr hhd_m
              have hsegs_eq : decomposeRuns (m + 1) isM =
                  ⟨0, hd.l₂.succ, Fin.zero_le _, false⟩ :: tl.map LeafSeg.succ := by
                simp [decomposeRuns, h0f, hrest, hhd_f, rest, isM']
              dsimp only []
              rw [hsegs_eq]
              refine ⟨fun _ _ h => by injection h with h1 _; rw [← h1]; rfl, ?_, ?_, ?_, ?_, ?_⟩
              · intro s hs
                rcases List.mem_cons.mp hs with rfl | hs_map
                · refine ⟨fun h => Bool.noConfusion h, ?_, Or.inl rfl, ?_⟩
                  · intro _ l
                    refine Fin.cases ?_ (fun v hv => ?_) l
                    · intro _; exact h0f
                    · refine (hseg' hd hhd_in).2.1 hhd_f v ?_
                      rcases Finset.mem_Icc.mp hv with ⟨_, h2⟩
                      exact Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by rw [hhd_0]; exact Nat.zero_le _),
                        Fin.succ_le_succ_iff.mp h2⟩
                  · exact hright_lift hd hhd_in
                · rcases List.mem_map.mp hs_map with ⟨s', hs'_tl, rfl⟩
                  have hs'_rest : s' ∈ rest := hrest ▸ List.mem_cons_of_mem _ hs'_tl
                  rcases hseg' s' hs'_rest with ⟨hm', hu', hl', _⟩
                  refine ⟨?_, ?_, ?_, hright_lift s' hs'_rest⟩
                  · intro hms; rcases hm' hms with ⟨heq, his⟩
                    exact ⟨congrArg Fin.succ heq, his⟩
                  · intro hus l
                    refine Fin.cases ?_ (fun v hv => hu' hus v ?_) l
                    · intro hmem
                      have hle : s'.l₁.val + 1 ≤ 0 := Fin.le_def.mp (Finset.mem_Icc.mp hmem).1
                      omega
                    · rcases Finset.mem_Icc.mp hv with ⟨h1, h2⟩
                      exact Finset.mem_Icc.mpr ⟨Fin.succ_le_succ_iff.mp h1, Fin.succ_le_succ_iff.mp h2⟩
                  · have hpos_s' := htl_l₁_pos s' hs'_tl
                    rcases hl' with hl0 | hlm | ⟨lp', hlp1, hlp2⟩
                    · omega
                    · exact Or.inr (Or.inl hlm)
                    · exact Or.inr (Or.inr ⟨lp'.succ, hlp1, by dsimp [LeafSeg.succ]; omega⟩)
              · have hpw_cons := hrest ▸ hpw'
                rcases List.pairwise_cons.mp hpw_cons with ⟨hhd_disj, hpw_tl⟩
                refine List.pairwise_cons.mpr
                  ⟨?_, List.pairwise_map.mpr (hpw_tl.imp (fun {_ _} h => hsucc_disj _ _ h))⟩
                intro s hs_map
                rcases List.mem_map.mp hs_map with ⟨s', hs'_tl, rfl⟩
                rw [Finset.disjoint_left]
                intro u
                refine Fin.cases ?_ (fun v => ?_) u
                · intro _ hu2
                  have hle : s'.l₁.val + 1 ≤ 0 := Fin.le_def.mp (Finset.mem_Icc.mp hu2).1
                  omega
                · intro hu1 hu2
                  have hv_hd : v ∈ Finset.Icc hd.l₁ hd.l₂ :=
                    Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by rw [hhd_0]; exact Nat.zero_le _),
                      Fin.succ_le_succ_iff.mp (Finset.mem_Icc.mp hu1).2⟩
                  have hv_s' : v ∈ Finset.Icc s'.l₁ s'.l₂ := by
                    rcases Finset.mem_Icc.mp hu2 with ⟨h1, h2⟩
                    exact Finset.mem_Icc.mpr ⟨Fin.succ_le_succ_iff.mp h1, Fin.succ_le_succ_iff.mp h2⟩
                  exact Finset.disjoint_left.mp (hhd_disj s' hs'_tl) hv_hd hv_s'
              · intro l
                refine Fin.cases ?_ (fun v => ?_) l
                · exact ⟨⟨0, hd.l₂.succ, Fin.zero_le _, false⟩, List.mem_cons_self,
                    Finset.mem_Icc.mpr ⟨le_rfl, Fin.zero_le _⟩⟩
                · obtain ⟨s', hs', hv⟩ := hcov' v
                  rw [hrest] at hs'
                  rcases List.mem_cons.mp hs' with hEq | hs'_tl
                  · rw [hEq] at hv
                    refine ⟨⟨0, hd.l₂.succ, Fin.zero_le _, false⟩, List.mem_cons_self, ?_⟩
                    exact Finset.mem_Icc.mpr ⟨Fin.zero_le _,
                      Fin.succ_le_succ_iff.mpr (Finset.mem_Icc.mp hv).2⟩
                  · refine ⟨s'.succ, List.mem_cons_of_mem _ (List.mem_map_of_mem hs'_tl), ?_⟩
                    rcases Finset.mem_Icc.mp hv with ⟨h1, h2⟩
                    exact Finset.mem_Icc.mpr ⟨Fin.succ_le_succ_iff.mpr h1, Fin.succ_le_succ_iff.mpr h2⟩
              · rw [hmCnt_split]
                simp only [h0f, Bool.false_eq_true, ↓reduceIte, zero_add]
                have hmc_tl : (tl.filter (·.markedSeg)).length = mCnt' := by
                  rw [hrest, List.filter_cons_of_neg (by simp [hhd_f])] at hmcnt'
                  exact hmcnt'
                rw [List.filter_cons_of_neg (by simp), List.filter_map]
                have : (LeafSeg.markedSeg ∘ @LeafSeg.succ m) = LeafSeg.markedSeg := rfl
                rw [this, List.length_map, hmc_tl]
              · rw [hmCnt_split]
                simp only [h0f, Bool.false_eq_true, ↓reduceIte, zero_add, startsWithUnmarked,
                  Bool.not_false]
                have huc_tl : 1 + (tl.filter (!·.markedSeg)).length ≤ mCnt' + 1 := by
                  have hstart_t : startsWithUnmarked (hd :: tl) = true := by
                    simp [startsWithUnmarked, hhd_f]
                  rw [hrest, hstart_t, List.filter_cons_of_pos (by simp [hhd_f]),
                    List.length_cons] at hucnt'
                  simpa [Nat.add_comm] using hucnt'
                rw [List.filter_cons_of_pos rfl, List.length_cons, List.filter_map]
                have : ((fun x : LeafSeg (m + 1) => !x.markedSeg) ∘ @LeafSeg.succ m) =
                    fun x : LeafSeg m => !x.markedSeg := rfl
                rw [this, List.length_map]
                omega

/-! ### Private-Grid Block Subroutine (Lines 1375–1382) -/

/-- Readers `i : Fin k` that appear in at least one prescribed moment for color `c`
(line 1317: "each color names at most `k^{1-c}` readers"). -/
def RecordedMomentProblem.readersOfColor {n k M₀ D : ℕ} {Color : Type}
    [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (c : Color) : Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k =>
    ∃ r : Fin D, inp.momentReader r = i ∧ inp.momentColor r = c)

lemma activeReaders_eq_biUnion {n k M₀ D : ℕ} {Color : Type}
    [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (S : Finset Color) :
    activeReaders inp S = S.biUnion inp.readersOfColor := by
  ext i
  simp only [activeReaders, RecordedMomentProblem.readersOfColor, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_biUnion]
  exact ⟨fun ⟨r, hr1, hr2⟩ => ⟨inp.momentColor r, hr2, r, hr1, rfl⟩,
    fun ⟨c, hcS, r, hr1, hr2⟩ => ⟨r, hr1, hr2.symm ▸ hcS⟩⟩

lemma activeReaders_card_le {n k M₀ D : ℕ} {Color : Type}
    [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color) {R : ℕ}
    (hR : ∀ c : Color, (inp.readersOfColor c).card ≤ R) (S : Finset Color) :
    (activeReaders inp S).card ≤ S.card * R := by
  rw [activeReaders_eq_biUnion]
  calc (S.biUnion inp.readersOfColor).card
      ≤ ∑ c ∈ S, (inp.readersOfColor c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ S, R := Finset.sum_le_sum fun c _ => hR c
    _ = S.card * R := by simp

/-- Sequentially execute `M` `RWTree` computations with heterogeneous query budgets `q : Fin M → ℕ`,
using total budget `∑ u : Fin M, q u`. -/
private def runFinHetero {n : ℕ} {α : Type} :
    (M : ℕ) → ((u : Fin M) → RWTree n α) → RWTree n (Fin M → α)
  | 0, _ => .pure (fun u => Fin.elim0 u)
  | m + 1, step =>
      (step 0).bind fun r0 =>
        (runFinHetero m (fun u => step u.succ)).map fun rRest =>
          Fin.cases r0 rRest

private lemma spec_runFinHetero {n : ℕ} {α : Type} {V : Fin n → CakeValuation} :
    ∀ (M : ℕ) (step : (u : Fin M) → RWTree n α) (post : (u : Fin M) → α → Prop)
      (q : Fin M → ℕ),
      (∀ u : Fin M, RWTree.Spec V (post u) (q u) (step u)) →
      RWTree.Spec V (fun f => ∀ u : Fin M, post u (f u)) (∑ u : Fin M, q u)
        (runFinHetero M step)
  | 0, _, _, _, _ => by
      simp only [runFinHetero, Finset.univ_eq_empty, Finset.sum_empty]
      exact .pure (fun u => Fin.elim0 u)
  | m + 1, step, post, q, hstep => by
      rw [Fin.sum_univ_succ]
      dsimp [runFinHetero, RWTree.map]
      have h0 := hstep 0
      have hrest := spec_runFinHetero m (fun u => step u.succ) (fun u => post u.succ)
        (fun u => q u.succ) (fun u => hstep u.succ)
      have hbud : q 0 + ((∑ i : Fin m, q i.succ) + 0) ≤ q 0 + ∑ i : Fin m, q i.succ := by omega
      refine (h0.bind fun r0 hr0 => hrest.bind (q₂ := 0) fun rRest hrRest => .pure ?_).mono_budget hbud
      intro u
      exact Fin.cases hr0 (fun v => hrRest v) u

/-- Publicly evaluate a valid `ChartCell` `C` in all `k` participating rows (`k` queries). -/
private noncomputable def readCellPublic {n k M₀ D : ℕ} {Color : Type} [Fintype Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (C : ChartCell) :
    RWTree n (Fin k → ℝ) :=
  runOnFinset Finset.univ (fun _ => 0)
    (fun i => RWTree.askEval (inp.buyers i) C.a C.b)

private lemma spec_readCellPublic {n k M₀ D : ℕ} {Color : Type} [Fintype Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (V : Fin n → CakeValuation)
    (C : ChartCell) (hC : C.Valid) :
    RWTree.Spec V
      (fun row => ∀ i : Fin k, row i = (V (inp.buyers i)).val C.toSet)
      k
      (readCellPublic inp C) := by
  unfold readCellPublic
  have hbatch := spec_runOnFinset (Finset.univ : Finset (Fin k)) (fun _ => 0)
    (fun i => RWTree.askEval (inp.buyers i) C.a C.b)
    (fun i r => r = (V (inp.buyers i)).val (Set.Icc C.a C.b))
    1 (fun i _ => RWTree.Spec.askEval (inp.buyers i) hC.1 hC.2.1 hC.2.2)
  have hbud : 1 * (Finset.univ : Finset (Fin k)).card ≤ k := by simp
  refine (hbatch.mono_post ?_).mono_budget hbud
  rintro row ⟨h1, _⟩ i
  rw [h1 i (Finset.mem_univ i), ChartCell.val_eq_Icc _ C hC.2.1]

private lemma sum_segs_Icc_eq_univ {N : ℕ} (segs : List (LeafSeg N))
    (hpw : segs.Pairwise (fun s₁ s₂ => Disjoint (Finset.Icc s₁.l₁ s₁.l₂) (Finset.Icc s₂.l₁ s₂.l₂)))
    (hcov : ∀ l : Fin N, ∃ s ∈ segs, l ∈ Finset.Icc s.l₁ s.l₂)
    (f : Fin N → ℝ) :
    (segs.map (fun s => ∑ l ∈ Finset.Icc s.l₁ s.l₂, f l)).sum = ∑ l : Fin N, f l := by
  let unionOf : List (LeafSeg N) → Finset (Fin N) :=
    List.foldr (fun s acc => Finset.Icc s.l₁ s.l₂ ∪ acc) ∅
  have hmem_union : ∀ (xs : List (LeafSeg N)) (l : Fin N),
      l ∈ unionOf xs ↔ ∃ s ∈ xs, l ∈ Finset.Icc s.l₁ s.l₂ := by
    intro xs l
    induction xs with
    | nil => simp [unionOf]
    | cons hd tl ih =>
        simp only [unionOf, List.foldr_cons, Finset.mem_union, ih, List.mem_cons,
          exists_eq_or_imp]
  have hsum_union : ∀ (xs : List (LeafSeg N)),
      xs.Pairwise (fun s₁ s₂ => Disjoint (Finset.Icc s₁.l₁ s₁.l₂) (Finset.Icc s₂.l₁ s₂.l₂)) →
      (xs.map (fun s => ∑ l ∈ Finset.Icc s.l₁ s.l₂, f l)).sum = ∑ l ∈ unionOf xs, f l := by
    intro xs
    induction xs with
    | nil => intro _; simp [unionOf]
    | cons hd tl ih =>
        intro hpw_xs
        rcases List.pairwise_cons.mp hpw_xs with ⟨hhd_disj, hpw_tl⟩
        have hdisj_u : Disjoint (Finset.Icc hd.l₁ hd.l₂) (unionOf tl) := by
          rw [Finset.disjoint_left]
          intro l hl1 hl2
          obtain ⟨s', hs', hl2'⟩ := (hmem_union tl l).mp hl2
          exact Finset.disjoint_left.mp (hhd_disj s' hs') hl1 hl2'
        simp only [List.map_cons, List.sum_cons, unionOf, List.foldr_cons]
        rw [Finset.sum_union hdisj_u, ih hpw_tl]
  rw [hsum_union segs hpw]
  have huniv : unionOf segs = Finset.univ := by
    ext l
    simp only [Finset.mem_univ, iff_true, hmem_union]
    exact hcov l
  rw [huniv]

/-- For a list of segments `xs : List (LeafSeg N)` inside a single coarse cell `(origIdx, supp)`,
publicly read `mergeLeaves cellOf s.l₁ s.l₂` in all `k` rows for every `s ∈ xs`, placing unmarked
monochromatic runs (`s.markedSeg = false`) into `FrozenEntry`s and marked singletons
(`s.markedSeg = true`) into `LiveEntry`s. -/
private noncomputable def readAndClassifySegs {n k M₀ D N : ℕ} {Color : Type}
    [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color)
    (origIdx : Fin M₀) (supp : Finset Color)
    (cellOf : Fin N → ChartCell) (p_u : Fin N → Color → ℝ) :
    List (LeafSeg N) →
      RWTree n (List (FrozenEntry k M₀ Color) × List (LiveEntry k M₀ Color))
  | [] => .pure ([], [])
  | s :: rest =>
      let C_s := mergeLeaves cellOf s.l₁ s.l₂
      (readCellPublic inp C_s).bind fun pub_s =>
        (readAndClassifySegs inp origIdx supp cellOf p_u rest).map fun resRest =>
          if s.markedSeg then
            let le : LiveEntry k M₀ Color :=
              { cell := C_s
                origIdx := origIdx
                supp := supp
                p := p_u s.l₁
                pubVal := pub_s }
            (resRest.1, le :: resRest.2)
          else
            let rSupp := rateSupp p_u s.l₁
            let c₀ := if hne : rSupp.Nonempty then hne.choose else inp.defaultColor
            let fe : FrozenEntry k M₀ Color :=
              { cell := C_s
                origIdx := origIdx
                color := c₀
                pubVal := pub_s }
            (fe :: resRest.1, resRest.2)

private lemma spec_readAndClassifySegs {n k M₀ D N : ℕ} {Color : Type}
    [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (V : Fin n → CakeValuation)
    {hN : 1 ≤ N} {parentCell : ChartCell} {origIdx : Fin M₀} {supp : Finset Color}
    {cellOf : Fin N → ChartCell} {p_u : Fin N → Color → ℝ}
    {isM : Fin N → Bool} {endSet : Finset ℝ} {newMassBound : ℝ}
    (hsub : IsContiguousSubdivision hN parentCell cellOf)
    (hparent_sub : parentCell.toSet ⊆ (inp.cells origIdx).toSet)
    (hpa : parentCell.a ∈ inp.origEndpoints ∨ parentCell.a ∈ endSet)
    (hpb : parentCell.b ∈ inp.origEndpoints ∨ parentCell.b ∈ endSet)
    (hend_m : ∀ l : Fin N, isM l = true → (cellOf l).a ∈ endSet ∧ (cellOf l).b ∈ endSet)
    (hsupp_ne : supp.Nonempty)
    (hp_nn : ∀ l c, 0 ≤ p_u l c)
    (hp_supp : ∀ l c, c ∉ supp → p_u l c = 0)
    (hp_sum : ∀ l, ∑ c : Color, p_u l c = 1)
    (hp_int : ∀ l, isM l = false → ∃ c₀ ∈ supp, p_u l c₀ = 1 ∧ ∀ c, c ≠ c₀ → p_u l c = 0)
    (hp_run : ∀ l₁ l₂, l₁ ≤ l₂ → (∀ l, l₁ ≤ l → l ≤ l₂ → isM l = false) → p_u l₁ = p_u l₂)
    (hmass_leaf : ∀ l : Fin N, activeMass inp V supp (cellOf l) ≤ newMassBound) :
    ∀ (xs : List (LeafSeg N)),
      (∀ s ∈ xs,
        (s.markedSeg = true → s.l₁ = s.l₂ ∧ isM s.l₁ = true) ∧
        (s.markedSeg = false → ∀ l ∈ Finset.Icc s.l₁ s.l₂, isM l = false) ∧
        (s.l₁.val = 0 ∨ isM s.l₁ = true ∨ ∃ lp : Fin N, isM lp = true ∧ lp.val + 1 = s.l₁.val) ∧
        (s.l₂.val + 1 = N ∨ isM s.l₂ = true ∨ ∃ ln : Fin N, isM ln = true ∧ s.l₂.val + 1 = ln.val)) →
      xs.Pairwise (fun s₁ s₂ => Disjoint (Finset.Icc s₁.l₁ s₁.l₂) (Finset.Icc s₂.l₁ s₂.l₂)) →
      RWTree.Spec V
        (fun res =>
          (∀ fe ∈ res.1,
            fe.cell.Valid ∧
            fe.cell.toSet ⊆ (inp.cells fe.origIdx).toSet ∧
            (fe.cell.a ∈ inp.origEndpoints ∨ fe.cell.a ∈ endSet) ∧
            (fe.cell.b ∈ inp.origEndpoints ∨ fe.cell.b ∈ endSet) ∧
            (∀ i : Fin k, fe.pubVal i = (V (inp.buyers i)).val fe.cell.toSet)) ∧
          (∀ le ∈ res.2,
            le.cell.Valid ∧
            le.cell.toSet ⊆ (inp.cells le.origIdx).toSet ∧
            (le.cell.a ∈ inp.origEndpoints ∨ le.cell.a ∈ endSet) ∧
            (le.cell.b ∈ inp.origEndpoints ∨ le.cell.b ∈ endSet) ∧
            le.supp.Nonempty ∧
            (∀ c, 0 ≤ le.p c) ∧
            (∀ c, c ∉ le.supp → le.p c = 0) ∧
            (∑ c : Color, le.p c = 1) ∧
            (∀ i : Fin k, le.pubVal i = (V (inp.buyers i)).val le.cell.toSet) ∧
            activeMass inp V le.supp le.cell ≤ newMassBound) ∧
          (res.1.map (·.cell) ++ res.2.map (·.cell)).Pairwise
            (fun C₁ C₂ => Disjoint C₁.toSet C₂.toSet) ∧
          (⋃ C ∈ res.1.map (·.cell) ++ res.2.map (·.cell), C.toSet) =
            (⋃ s ∈ xs, (mergeLeaves cellOf s.l₁ s.l₂).toSet) ∧
          (∀ r : Fin D,
            let c_r := inp.momentColor r
            let i_r := inp.momentReader r
            (res.1.map (fun fe =>
              if fe.color = c_r then
                inp.rowScale i_r * inp.weightVal r fe.origIdx *
                  (V (inp.buyers i_r)).val fe.cell.toSet
              else 0)).sum +
            (res.2.map (fun le =>
              le.p c_r * inp.rowScale i_r * inp.weightVal r le.origIdx *
                (V (inp.buyers i_r)).val le.cell.toSet)).sum =
            (xs.map (fun s =>
              ∑ l ∈ Finset.Icc s.l₁ s.l₂,
                p_u l c_r * inp.rowScale i_r * inp.weightVal r origIdx *
                  (V (inp.buyers i_r)).val (cellOf l).toSet)).sum))
        (k * xs.length)
        (readAndClassifySegs inp origIdx supp cellOf p_u xs) := by
  have hleaves_disj := contiguous_leaves_disjoint hsub
  have hseg_disj : ∀ s₁ s₂ : LeafSeg N,
      Disjoint (Finset.Icc s₁.l₁ s₁.l₂) (Finset.Icc s₂.l₁ s₂.l₂) →
      Disjoint (mergeLeaves cellOf s₁.l₁ s₁.l₂).toSet
               (mergeLeaves cellOf s₂.l₁ s₂.l₂).toSet := by
    intro s₁ s₂ hdisj
    rw [(mergeLeaves_toSet_and_val hsub s₁.hle).1, (mergeLeaves_toSet_and_val hsub s₂.hle).1,
        Set.disjoint_iUnion₂_left]
    intro l₁ hl₁
    rw [Set.disjoint_iUnion₂_right]
    intro l₂ hl₂
    have hne : l₁ ≠ l₂ := fun heq => Finset.disjoint_left.mp hdisj hl₁ (heq ▸ hl₂)
    exact hleaves_disj hne
  intro xs
  induction xs with
  | nil =>
      intro _ _
      simp only [readAndClassifySegs, List.length_nil, mul_zero]
      refine .pure ⟨fun _ h => False.elim (List.not_mem_nil h),
        fun _ h => False.elim (List.not_mem_nil h),
        List.Pairwise.nil, by simp, fun _ => by simp⟩
  | cons s rest ih =>
      intro hseg_xs hpw_xs
      rcases List.pairwise_cons.mp hpw_xs with ⟨hs_disj_rest, hpw_rest⟩
      have hs_prop := hseg_xs s List.mem_cons_self
      let C_s := mergeLeaves cellOf s.l₁ s.l₂
      have hCs_valid : C_s.Valid := mergeLeaves_valid hsub s.hle
      have hCs_sub : C_s.toSet ⊆ (inp.cells origIdx).toSet :=
        Set.Subset.trans (contiguous_subset_parent hsub s.hle) hparent_sub
      have hCs_a : C_s.a ∈ inp.origEndpoints ∨ C_s.a ∈ endSet := by
        rcases hs_prop.2.2.1 with hl0 | hlm | ⟨lp, hlp_m, hlp_eq⟩
        · have hs0 : s.l₁ = ⟨0, hN⟩ := Fin.ext hl0
          dsimp [C_s, mergeLeaves]; rw [hs0, hsub.2.1]; exact hpa
        · exact Or.inr (hend_m s.l₁ hlm).1
        · have hlt : lp.val + 1 < N := by have := s.l₁.isLt; omega
          have hadj := (hsub.2.2.2.2 lp.val hlt).2
          have hlp_fin : (⟨lp.val, Nat.lt_of_succ_lt hlt⟩ : Fin N) = lp := Fin.ext rfl
          have hsl₁_fin : (⟨lp.val + 1, hlt⟩ : Fin N) = s.l₁ := Fin.ext hlp_eq
          rw [hlp_fin, hsl₁_fin] at hadj
          dsimp [C_s, mergeLeaves]; rw [← hadj]
          exact Or.inr (hend_m lp hlp_m).2
      have hCs_b : C_s.b ∈ inp.origEndpoints ∨ C_s.b ∈ endSet := by
        rcases hs_prop.2.2.2 with hrN | hrm | ⟨ln, hln_m, hln_eq⟩
        · have hsN : s.l₂ = ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
          dsimp [C_s, mergeLeaves]; rw [hsN, hsub.2.2.1]; exact hpb
        · exact Or.inr (hend_m s.l₂ hrm).2
        · have hlt : s.l₂.val + 1 < N := by have := ln.isLt; omega
          have hadj := (hsub.2.2.2.2 s.l₂.val hlt).2
          have hsl₂_fin : (⟨s.l₂.val, Nat.lt_of_succ_lt hlt⟩ : Fin N) = s.l₂ := Fin.ext rfl
          have hln_fin : (⟨s.l₂.val + 1, hlt⟩ : Fin N) = ln := Fin.ext hln_eq
          rw [hsl₂_fin, hln_fin] at hadj
          dsimp [C_s, mergeLeaves]; rw [hadj]
          exact Or.inr (hend_m ln hln_m).1
      have hread1 := spec_readCellPublic inp V C_s hCs_valid
      have hreadRest := ih (fun s' hs' => hseg_xs s' (List.mem_cons_of_mem _ hs')) hpw_rest
      dsimp [readAndClassifySegs, RWTree.map]
      have hbud : k + (k * rest.length + 0) ≤ k * (rest.length + 1) := by ring_nf; omega
      refine (hread1.bind fun pub_s hpub_s =>
        hreadRest.bind (q₂ := 0) fun resRest hrest => .pure ?_).mono_budget hbud
      rcases hrest with ⟨hfroz_rest, hlive_rest, hpw_cells_rest, hunion_rest, hmom_rest⟩
      have hCs_disj_rest :
          ∀ C' ∈ resRest.1.map (·.cell) ++ resRest.2.map (·.cell),
            Disjoint C_s.toSet C'.toSet := by
        intro C' hC'
        have hC'_sub : C'.toSet ⊆ ⋃ C'' ∈ resRest.1.map (·.cell) ++ resRest.2.map (·.cell), C''.toSet :=
          subset_list_biUnion ChartCell.toSet hC'
        rw [hunion_rest] at hC'_sub
        have hdisj_U : Disjoint C_s.toSet (⋃ s' ∈ rest, (mergeLeaves cellOf s'.l₁ s'.l₂).toSet) := by
          rw [Set.disjoint_iUnion₂_right]
          intro s' hs'
          exact hseg_disj s s' (hs_disj_rest s' hs')
        exact hdisj_U.mono_right hC'_sub
      by_cases hms : s.markedSeg = true
      · -- Marked singleton segment (`s.l₁ = s.l₂`)
        simp only [hms, ↓reduceIte]
        rcases hs_prop.1 hms with ⟨hl12, _⟩
        have hCs_eq : mergeLeaves cellOf s.l₁ s.l₂ = cellOf s.l₁ := by
          dsimp [mergeLeaves]; rw [← hl12]
        refine ⟨hfroz_rest, ?_, ?_, ?_, ?_⟩
        · intro le hle
          rcases List.mem_cons.mp hle with rfl | hle_rest
          · refine ⟨hCs_valid, hCs_sub, hCs_a, hCs_b, hsupp_ne, hp_nn s.l₁, hp_supp s.l₁,
              hp_sum s.l₁, hpub_s, ?_⟩
            dsimp
            rw [hCs_eq]
            exact hmass_leaf s.l₁
          · exact hlive_rest le hle_rest
        · simp only [List.map_cons]
          have hperm :
              (resRest.1.map (·.cell) ++ (C_s :: resRest.2.map (·.cell))).Perm
              (C_s :: (resRest.1.map (·.cell) ++ resRest.2.map (·.cell))) :=
            List.perm_middle
          exact (List.pairwise_cons.mpr ⟨hCs_disj_rest, hpw_cells_rest⟩).perm hperm.symm
            (fun {_ _} h => Disjoint.symm h)
        · simp only [List.map_cons]
          have hU1 :
              (⋃ C ∈ resRest.1.map (·.cell) ++ (C_s :: resRest.2.map (·.cell)), C.toSet) =
              C_s.toSet ∪ (⋃ C ∈ resRest.1.map (·.cell) ++ resRest.2.map (·.cell), C.toSet) := by
            ext x; simp [or_left_comm]
          have hU2 :
              (⋃ s' ∈ s :: rest, (mergeLeaves cellOf s'.l₁ s'.l₂).toSet) =
              C_s.toSet ∪ (⋃ s' ∈ rest, (mergeLeaves cellOf s'.l₁ s'.l₂).toSet) := by
            ext x; simp [C_s]
          rw [hU1, hunion_rest, hU2]
        · intro r
          have hmr := hmom_rest r
          dsimp only [] at hmr ⊢
          simp only [List.map_cons, List.sum_cons]
          have hIcc : Finset.Icc s.l₁ s.l₂ = {s.l₁} := by rw [← hl12, Finset.Icc_self]
          rw [hIcc, Finset.sum_singleton, ← hCs_eq, ← hmr]
          ring
      · -- Unmarked monochromatic run (`s.markedSeg = false`)
        have hms_f : s.markedSeg = false := Bool.eq_false_iff.mpr hms
        simp only [hms_f, Bool.false_eq_true, ↓reduceIte]
        have hunm_all : ∀ l ∈ Finset.Icc s.l₁ s.l₂, isM l = false := hs_prop.2.1 hms_f
        have hl₁_unm : isM s.l₁ = false :=
          hunm_all s.l₁ (Finset.mem_Icc.mpr ⟨le_rfl, s.hle⟩)
        obtain ⟨c_star, _, hc_star_one, hc_star_zero⟩ := hp_int s.l₁ hl₁_unm
        let rSupp := rateSupp p_u s.l₁
        let c₀ : Color := if hne : rSupp.Nonempty then hne.choose else inp.defaultColor
        have hc_star_in : c_star ∈ rSupp :=
          mem_rateSupp.mpr (by rw [hc_star_one]; exact zero_lt_one)
        have hrSupp_ne : rSupp.Nonempty := ⟨c_star, hc_star_in⟩
        have hc₀_eq : c₀ = c_star := by
          have hc₀_in : c₀ ∈ rSupp := by
            have : c₀ = hrSupp_ne.choose := dite_eq_left_of_eq_true (eq_true hrSupp_ne)
            rw [this]; exact hrSupp_ne.choose_spec
          have hpos : 0 < p_u s.l₁ c₀ := mem_rateSupp.mp hc₀_in
          by_contra hne
          have := hc_star_zero c₀ hne
          linarith
        have hrun_rate : ∀ l ∈ Finset.Icc s.l₁ s.l₂, ∀ c : Color,
            p_u l c = if c = c₀ then 1 else 0 := by
          intro l hl c
          rcases Finset.mem_Icc.mp hl with ⟨hl1, hl2⟩
          have hpeq := hp_run s.l₁ l hl1 fun l' h1' h2' =>
            hunm_all l' (Finset.mem_Icc.mpr ⟨h1', le_trans h2' hl2⟩)
          rw [← congrFun hpeq c, hc₀_eq]
          by_cases hcc : c = c_star
          · rw [hcc, ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]; exact hc_star_one
          · rw [ite_eq_right_iff.mpr (fun h => False.elim (hcc h))]; exact hc_star_zero c hcc
        refine ⟨?_, hlive_rest, ?_, ?_, ?_⟩
        · intro fe hfe
          rcases List.mem_cons.mp hfe with rfl | hfe_rest
          · exact ⟨hCs_valid, hCs_sub, hCs_a, hCs_b, hpub_s⟩
          · exact hfroz_rest fe hfe_rest
        · simp only [List.map_cons, List.cons_append]
          exact List.pairwise_cons.mpr ⟨hCs_disj_rest, hpw_cells_rest⟩
        · simp only [List.map_cons, List.cons_append]
          have hU1 :
              (⋃ C ∈ C_s :: (resRest.1.map (·.cell) ++ resRest.2.map (·.cell)), C.toSet) =
              C_s.toSet ∪ (⋃ C ∈ resRest.1.map (·.cell) ++ resRest.2.map (·.cell), C.toSet) := by
            ext x; simp
          have hU2 :
              (⋃ s' ∈ s :: rest, (mergeLeaves cellOf s'.l₁ s'.l₂).toSet) =
              C_s.toSet ∪ (⋃ s' ∈ rest, (mergeLeaves cellOf s'.l₁ s'.l₂).toSet) := by
            ext x; simp [C_s]
          rw [hU1, hunion_rest, hU2]
        · intro r
          let c_r := inp.momentColor r
          let i_r := inp.momentReader r
          let v_r := V (inp.buyers i_r)
          have hmr := hmom_rest r
          dsimp only [c_r, i_r, v_r] at hmr ⊢
          simp only [List.map_cons, List.sum_cons]
          have hseg_term :
              (if c₀ = inp.momentColor r then
                inp.rowScale (inp.momentReader r) * inp.weightVal r origIdx *
                  (V (inp.buyers (inp.momentReader r))).val C_s.toSet
              else 0) =
              ∑ l ∈ Finset.Icc s.l₁ s.l₂,
                p_u l (inp.momentColor r) * inp.rowScale (inp.momentReader r) *
                  inp.weightVal r origIdx *
                  (V (inp.buyers (inp.momentReader r))).val (cellOf l).toSet := by
            rw [(mergeLeaves_toSet_and_val hsub s.hle).2 (V (inp.buyers (inp.momentReader r)))]
            have hsum_eq :
                (∑ l ∈ Finset.Icc s.l₁ s.l₂,
                  p_u l (inp.momentColor r) * inp.rowScale (inp.momentReader r) *
                    inp.weightVal r origIdx *
                    (V (inp.buyers (inp.momentReader r))).val (cellOf l).toSet) =
                ∑ l ∈ Finset.Icc s.l₁ s.l₂,
                  ((if inp.momentColor r = c₀ then (1 : ℝ) else 0) *
                    (inp.rowScale (inp.momentReader r) * inp.weightVal r origIdx *
                      (V (inp.buyers (inp.momentReader r))).val (cellOf l).toSet)) := by
              refine Finset.sum_congr rfl fun l hl => ?_
              rw [hrun_rate l hl (inp.momentColor r)]
              ring
            rw [hsum_eq, ← Finset.mul_sum]
            by_cases hcc : c₀ = inp.momentColor r
            · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hcc)),
                  ite_eq_left_iff.mpr (fun h => False.elim (h hcc.symm)), one_mul, Finset.mul_sum]
            · rw [ite_eq_right_iff.mpr (fun h => False.elim (hcc h)),
                  ite_eq_right_iff.mpr (fun h => False.elim (hcc h.symm)), zero_mul]
          rw [hseg_term, ← hmr]
          ring

/-- Concatenate `M` pairs of lists `(f u).1, (f u).2`. -/
private def concatFinPairs {α β : Type*} :
    (M : ℕ) → (Fin M → List α × List β) → List α × List β
  | 0, _ => ([], [])
  | m + 1, f =>
      let rest := concatFinPairs m (fun u => f u.succ)
      ((f 0).1 ++ rest.1, (f 0).2 ++ rest.2)

private lemma concatFinPairs_spec {α β : Type*} (c₁ : α → ChartCell) (c₂ : β → ChartCell)
    (g₁ : α → ℝ) (g₂ : β → ℝ) :
    ∀ (M : ℕ) (f : Fin M → List α × List β) (U : Fin M → Set ℝ),
      (∀ u : Fin M,
        ((f u).1.map c₁ ++ (f u).2.map c₂).Pairwise (fun C₁ C₂ => Disjoint C₁.toSet C₂.toSet) ∧
        (⋃ C ∈ (f u).1.map c₁ ++ (f u).2.map c₂, C.toSet) = U u) →
      Pairwise (fun u₁ u₂ : Fin M => Disjoint (U u₁) (U u₂)) →
      let out := concatFinPairs M f
      (∀ x ∈ out.1, ∃ u : Fin M, x ∈ (f u).1) ∧
      (∀ y ∈ out.2, ∃ u : Fin M, y ∈ (f u).2) ∧
      (out.1.map c₁ ++ out.2.map c₂).Pairwise (fun C₁ C₂ => Disjoint C₁.toSet C₂.toSet) ∧
      (⋃ C ∈ out.1.map c₁ ++ out.2.map c₂, C.toSet) = (⋃ u : Fin M, U u) ∧
      (out.1.map g₁).sum = (∑ u : Fin M, ((f u).1.map g₁).sum) ∧
      (out.2.map g₂).sum = (∑ u : Fin M, ((f u).2.map g₂).sum)
  | 0, _, _, _, _ => by
      refine ⟨fun _ h => False.elim (List.not_mem_nil h),
        fun _ h => False.elim (List.not_mem_nil h),
        List.Pairwise.nil, ?_, by simp [concatFinPairs], by simp [concatFinPairs]⟩
      ext x; simp [concatFinPairs]
  | m + 1, f, U, hf, hU_disj => by
      obtain ⟨hmem1, hmem2, hpw_rest, hunion_rest, hsum1, hsum2⟩ :=
        concatFinPairs_spec c₁ c₂ g₁ g₂ m (fun u => f u.succ) (fun u => U u.succ)
          (fun u => hf u.succ)
          (fun _ _ hne => hU_disj (fun h => hne (Fin.succ_inj.mp h)))
      set rest := concatFinPairs m (fun u => f u.succ)
      rcases hf 0 with ⟨hpw0, hunion0⟩
      have hperm :
          (((f 0).1 ++ rest.1).map c₁ ++ ((f 0).2 ++ rest.2).map c₂).Perm
          (((f 0).1.map c₁ ++ (f 0).2.map c₂) ++ (rest.1.map c₁ ++ rest.2.map c₂)) := by
        simp only [List.map_append]
        have hmid :
            (rest.1.map c₁ ++ ((f 0).2.map c₂ ++ rest.2.map c₂)).Perm
            ((f 0).2.map c₂ ++ (rest.1.map c₁ ++ rest.2.map c₂)) := by
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.perm_append_comm.append_right _
        rw [List.append_assoc ((f 0).1.map c₁), List.append_assoc ((f 0).1.map c₁)]
        exact hmid.append_left _
      have hcross :
          ∀ C₁ ∈ (f 0).1.map c₁ ++ (f 0).2.map c₂,
          ∀ C₂ ∈ rest.1.map c₁ ++ rest.2.map c₂,
            Disjoint C₁.toSet C₂.toSet := by
        intro C₁ hC₁ C₂ hC₂
        have h1 : C₁.toSet ⊆ U 0 :=
          hunion0 ▸ subset_list_biUnion ChartCell.toSet hC₁
        have h2 : C₂.toSet ⊆ ⋃ u : Fin m, U u.succ :=
          hunion_rest ▸ subset_list_biUnion ChartCell.toSet hC₂
        have hdisj0 : Disjoint (U 0) (⋃ u : Fin m, U u.succ) := by
          rw [Set.disjoint_iUnion_right]
          intro u
          exact hU_disj (Fin.succ_ne_zero u).symm
        exact (hdisj0.mono_left h1).mono_right h2
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx0 | hxr
        · exact ⟨0, hx0⟩
        · obtain ⟨u, hu⟩ := hmem1 x hxr
          exact ⟨u.succ, hu⟩
      · intro y hy
        rcases List.mem_append.mp hy with hy0 | hyr
        · exact ⟨0, hy0⟩
        · obtain ⟨u, hu⟩ := hmem2 y hyr
          exact ⟨u.succ, hu⟩
      · exact (List.pairwise_append.mpr ⟨hpw0, hpw_rest, hcross⟩).perm hperm.symm
          (fun {_ _} h => Disjoint.symm h)
      · dsimp [concatFinPairs]
        have hU_perm :
            (⋃ C ∈ ((f 0).1 ++ rest.1).map c₁ ++ ((f 0).2 ++ rest.2).map c₂, C.toSet) =
            (⋃ C ∈ ((f 0).1.map c₁ ++ (f 0).2.map c₂) ++ (rest.1.map c₁ ++ rest.2.map c₂),
              C.toSet) := by
          ext x; simp only [Set.mem_iUnion, hperm.mem_iff]
        rw [hU_perm, list_biUnion_append ChartCell.toSet, hunion0, hunion_rest]
        ext x
        simp only [Set.mem_union, Set.mem_iUnion]
        exact ⟨fun h => h.elim (fun hx => ⟨0, hx⟩) (fun ⟨u, hx⟩ => ⟨u.succ, hx⟩),
          fun ⟨u, hx⟩ => Fin.cases (Or.inl) (fun v hv => Or.inr ⟨v, hv⟩) u hx⟩
      · dsimp [concatFinPairs]
        rw [List.map_append, List.sum_append, Fin.sum_univ_succ, hsum1]
      · dsimp [concatFinPairs]
        rw [List.map_append, List.sum_append, Fin.sum_univ_succ, hsum2]

private noncomputable local instance : DecidableEq ℝ := Classical.decEq ℝ

/-- One full depth-`ℓ` block of the Log-Free Bound (lines 1375–1382):
1. Vertex-freezes `st` (`M_c ≤ D` surviving fractional cells, `∑ supp.card ≤ 2 * D`),
2. Builds a private binary tree of `ℓ` weighted-median bisections inside each fractional cell
   using only its active readers (`≤ 4 * D * R * 2^ℓ` queries when each color names `≤ R` readers),
3. Applies **Lemma A.6 (`rounding_on_private_grid`)** on the `2^ℓ`-leaf private grids to preserve
   all `D` moments with at most `2 * D` marked leaves and monochromatic unmarked runs,
4. Freezes all unmarked runs and keeps only marked singletons as live cells, publishing both
   endpoints of every marked leaf (`≤ 4 * D` new public boundaries) and reading all `≤ 5 * D`
   merged segments in all `k` rows (`≤ 5 * k * D` queries). -/
private noncomputable def privateGridBlock {n k M₀ D : ℕ} {Color : Type}
    [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (ℓ : ℕ)
    (st : RoundingState k M₀ Color) :
    RWTree n (RoundingState k M₀ Color) :=
  let st₁ := vertexFreezeState inp st
  let M_c := st₁.live.length
  let allowed : Fin M_c → Finset Color := fun u => (st₁.live.get u).supp
  let p₀ : Fin M_c → Color → ℝ := fun u => (st₁.live.get u).p
  if h_ok :
      (∀ u : Fin M_c, (allowed u).Nonempty) ∧
      (∀ u c, 0 ≤ p₀ u c) ∧
      (∀ u c, c ∉ allowed u → p₀ u c = 0) ∧
      (∀ u, ∑ c ∈ allowed u, p₀ u c = 1) then
    (runFinHetero M_c (fun u =>
      let le_u := st₁.live.get u
      buildPrivateTree inp.buyers inp.rowScale (activeReaders inp le_u.supp) ℓ
        le_u.cell le_u.pubVal)).bind fun trees =>
      let L : Fin M_c → ℕ := fun _ => 2 ^ ℓ
      let vec : (u : Fin M_c) → Fin (L u) → Color → (Fin D → ℝ) :=
        fun u l c r =>
          if c = inp.momentColor r then
            let i_r := inp.momentReader r
            inp.rowScale i_r * inp.weightVal r (st₁.live.get u).origIdx * (trees u l).2 i_r
          else 0
      let hex := rounding_on_private_grid allowed h_ok.1 p₀ h_ok.2.1 h_ok.2.2.1 h_ok.2.2.2 vec
      let p_grid := Classical.choose hex
      let marked := Classical.choose (Classical.choose_spec hex)
      let markedEnds : Finset ℝ :=
        marked.biUnion (fun gl => {(trees gl.1 gl.2).1.a, (trees gl.1 gl.2).1.b})
      let isM : (u : Fin M_c) → Fin (2 ^ ℓ) → Bool :=
        fun u l => decide ((⟨u, l⟩ : GridLeaf M_c L) ∈ marked)
      let segs : (u : Fin M_c) → List (LeafSeg (2 ^ ℓ)) :=
        fun u => decomposeRuns (2 ^ ℓ) (isM u)
      (runFinHetero M_c (fun u =>
        let le_u := st₁.live.get u
        readAndClassifySegs inp le_u.origIdx le_u.supp
          (fun l => (trees u l).1) (p_grid u) (segs u))).map fun segResults =>
        let comb := concatFinPairs M_c segResults
        { frozen := st₁.frozen ++ comb.1
          live := comb.2
          newBounds := st₁.newBounds ∪ markedEnds }
  else
    .pure st₁

private lemma spec_privateGridBlock {n k M₀ D : ℕ} {Color : Type}
    [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (V : Fin n → CakeValuation)
    {R : ℕ} (hR : ∀ c : Color, (inp.readersOfColor c).card ≤ R)
    (ℓ : ℕ) {massBound : ℝ} {st : RoundingState k M₀ Color}
    (hst : StateValid inp V massBound st) :
    RWTree.Spec V
      (fun st' =>
        StateValid inp V (((3 / 4 : ℝ) ^ ℓ) * massBound) st' ∧
        st'.newBounds.card ≤ st.newBounds.card + 4 * D)
      (4 * D * R * (2 ^ ℓ) + 5 * k * D)
      (privateGridBlock inp ℓ st) := by
  obtain ⟨hst₁, hnb₁, hlen₁, _, hsupp_sum₁⟩ := vertexFreezeState_spec inp V hst
  rcases hst₁ with ⟨hfroz₁, hlive₁, hbounds₁, hdisj₁, hunion₁, hmom₁⟩
  set st₁ := vertexFreezeState inp st
  let M_c := st₁.live.length
  let allowed : Fin M_c → Finset Color := fun u => (st₁.live.get u).supp
  let p₀ : Fin M_c → Color → ℝ := fun u => (st₁.live.get u).p
  have h_ok :
      (∀ u : Fin M_c, (allowed u).Nonempty) ∧
      (∀ u c, 0 ≤ p₀ u c) ∧
      (∀ u c, c ∉ allowed u → p₀ u c = 0) ∧
      (∀ u, ∑ c ∈ allowed u, p₀ u c = 1) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u; exact (hlive₁ _ (List.get_mem st₁.live u)).2.2.2.2.1
    · intro u; exact (hlive₁ _ (List.get_mem st₁.live u)).2.2.2.2.2.1
    · intro u; exact (hlive₁ _ (List.get_mem st₁.live u)).2.2.2.2.2.2.1
    · intro u
      have hlu := hlive₁ _ (List.get_mem st₁.live u)
      rw [Finset.sum_subset (Finset.subset_univ (allowed u))
        (fun c _ hc => hlu.2.2.2.2.2.2.1 c hc)]
      exact hlu.2.2.2.2.2.2.2.1
  unfold privateGridBlock
  rw [dite_eq_left_of_eq_true (eq_true h_ok)]
  -- Step 1: Build private trees of depth `ℓ` across all `u : Fin M_c`
  have htrees_spec := spec_runFinHetero M_c
    (fun u =>
      let le_u := st₁.live.get u
      buildPrivateTree inp.buyers inp.rowScale (activeReaders inp le_u.supp) ℓ
        le_u.cell le_u.pubVal)
    (fun u leaves =>
      let le_u := st₁.live.get u
      let act_u := activeReaders inp le_u.supp
      IsContiguousSubdivision (Nat.two_pow_pos ℓ) le_u.cell (fun l => (leaves l).1) ∧
      (∀ (l : Fin (2 ^ ℓ)) (i : Fin k),
        i ∈ act_u → (leaves l).2 i = (V (inp.buyers i)).val (leaves l).1.toSet) ∧
      (∀ l : Fin (2 ^ ℓ),
        ∑ i ∈ act_u, inp.rowScale i * (V (inp.buyers i)).val (leaves l).1.toSet ≤
          ((3 / 4 : ℝ) ^ ℓ) * ∑ i ∈ act_u, inp.rowScale i * le_u.pubVal i))
    (fun u => 2 * (2 ^ ℓ - 1) * (activeReaders inp (st₁.live.get u).supp).card)
    (fun u => by
      have hlu := hlive₁ _ (List.get_mem st₁.live u)
      exact spec_buildPrivateTree V inp.buyers inp.rowScale inp.hscale_nn
        (activeReaders inp (st₁.live.get u).supp) ℓ (st₁.live.get u).cell hlu.1
        (st₁.live.get u).pubVal (fun i _ => hlu.2.2.2.2.2.2.2.2.1 i))
  have htree_q_le :
      (∑ u : Fin M_c, 2 * (2 ^ ℓ - 1) * (activeReaders inp (st₁.live.get u).supp).card) ≤
        4 * D * R * (2 ^ ℓ) := by
    have hact_tot :
        (∑ u : Fin M_c, (activeReaders inp (st₁.live.get u).supp).card) ≤ 2 * D * R := by
      calc (∑ u : Fin M_c, (activeReaders inp (st₁.live.get u).supp).card)
          ≤ ∑ u : Fin M_c, (st₁.live.get u).supp.card * R :=
            Finset.sum_le_sum fun u _ => activeReaders_card_le inp hR _
        _ = (∑ u : Fin M_c, (st₁.live.get u).supp.card) * R := (Finset.sum_mul _ _ _).symm
        _ = (st₁.live.map (fun le => le.supp.card)).sum * R := by
            rw [list_nat_sum_fin_get (fun le => le.supp.card) st₁.live]
        _ ≤ (2 * D) * R := Nat.mul_le_mul_right R hsupp_sum₁
        _ = 2 * D * R := by ring
    calc (∑ u : Fin M_c, 2 * (2 ^ ℓ - 1) * (activeReaders inp (st₁.live.get u).supp).card)
        = 2 * (2 ^ ℓ - 1) * ∑ u : Fin M_c, (activeReaders inp (st₁.live.get u).supp).card :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (2 ^ ℓ) * (2 * D * R) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)) hact_tot
      _ = 4 * D * R * (2 ^ ℓ) := by ring
  refine (htrees_spec.bind (q₂ := 5 * k * D) fun trees htrees => ?_).mono_budget
    (Nat.add_le_add_right htree_q_le (5 * k * D))
  -- Step 2: Unpack Lemma A.6 (`rounding_on_private_grid`) on `trees`
  let L : Fin M_c → ℕ := fun _ => 2 ^ ℓ
  let vec : (u : Fin M_c) → Fin (L u) → Color → (Fin D → ℝ) :=
    fun u l c r =>
      if c = inp.momentColor r then
        let i_r := inp.momentReader r
        inp.rowScale i_r * inp.weightVal r (st₁.live.get u).origIdx * (trees u l).2 i_r
      else 0
  let hex := rounding_on_private_grid allowed h_ok.1 p₀ h_ok.2.1 h_ok.2.2.1 h_ok.2.2.2 vec
  set p_grid := Classical.choose hex
  set marked := Classical.choose (Classical.choose_spec hex)
  rcases Classical.choose_spec (Classical.choose_spec hex) with
    ⟨hp_nn, hp_supp, hp_sum_allow, hp_vec, hmarked_card, hp_int, hp_run⟩
  have hp_sum_univ : ∀ (u : Fin M_c) (l : Fin (2 ^ ℓ)), ∑ c : Color, p_grid u l c = 1 := by
    intro u l
    rw [← hp_sum_allow u l]
    exact (Finset.sum_subset (Finset.subset_univ (allowed u))
      (fun c _ hc => hp_supp u l c hc)).symm
  let markedEnds : Finset ℝ :=
    marked.biUnion (fun gl => {(trees gl.1 gl.2).1.a, (trees gl.1 gl.2).1.b})
  let isM : (u : Fin M_c) → Fin (2 ^ ℓ) → Bool :=
    fun u l => decide ((⟨u, l⟩ : GridLeaf M_c L) ∈ marked)
  let segs : (u : Fin M_c) → List (LeafSeg (2 ^ ℓ)) :=
    fun u => decomposeRuns (2 ^ ℓ) (isM u)
  -- Bound total segment count `∑ u : Fin M_c, (segs u).length ≤ 5 * D`
  have hsegs_tot : (∑ u : Fin M_c, (segs u).length) ≤ 5 * D := by
    let mCnt : Fin M_c → ℕ :=
      fun u => (Finset.univ.filter (fun l : Fin (2 ^ ℓ) => isM u l = true)).card
    have hseg_u_le : ∀ u : Fin M_c, (segs u).length ≤ 2 * mCnt u + 1 := by
      intro u
      obtain ⟨_, _, _, _, hmc, huc⟩ := decomposeRuns_spec (2 ^ ℓ) (isM u)
      have hperm := list_perm_filter_not (·.markedSeg) (segs u)
      have hlen_split : (segs u).length =
          ((segs u).filter (·.markedSeg)).length +
            ((segs u).filter (!·.markedSeg)).length := by
        rw [← hperm.length_eq, List.length_append]
      have h1 : (if startsWithUnmarked (segs u) then 1 else 0) ≤ 1 := by
        cases startsWithUnmarked (segs u) <;> simp
      dsimp only [segs, mCnt] at hlen_split h1 ⊢
      omega
    have hmCnt_sum : (∑ u : Fin M_c, mCnt u) = marked.card := by
      have hcard_eq : marked.card =
          ∑ gl : GridLeaf M_c L, if gl ∈ marked then 1 else 0 := by
        rw [← Finset.card_filter]
        congr 1
        ext gl
        simp
      rw [hcard_eq, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp [mCnt, isM]
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp
    calc (∑ u : Fin M_c, (segs u).length)
        ≤ ∑ u : Fin M_c, (2 * mCnt u + 1) := Finset.sum_le_sum fun u _ => hseg_u_le u
      _ = 2 * (∑ u : Fin M_c, mCnt u) + M_c := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp [M_c]
      _ = 2 * marked.card + M_c := by rw [hmCnt_sum]
      _ ≤ 2 * (2 * D) + D := Nat.add_le_add (Nat.mul_le_mul_left 2 hmarked_card) hlen₁
      _ = 5 * D := by ring
  -- Step 3: Publicly read and classify all merged segments across `u : Fin M_c`
  let endSet := st₁.newBounds ∪ markedEnds
  let newMass := ((3 / 4 : ℝ) ^ ℓ) * massBound
  have hread_all := spec_runFinHetero M_c
    (fun u =>
      let le_u := st₁.live.get u
      readAndClassifySegs inp le_u.origIdx le_u.supp
        (fun l => (trees u l).1) (p_grid u) (segs u))
    (fun u res =>
      let le_u := st₁.live.get u
      (∀ fe ∈ res.1,
        fe.cell.Valid ∧
        fe.cell.toSet ⊆ (inp.cells fe.origIdx).toSet ∧
        (fe.cell.a ∈ inp.origEndpoints ∨ fe.cell.a ∈ endSet) ∧
        (fe.cell.b ∈ inp.origEndpoints ∨ fe.cell.b ∈ endSet) ∧
        (∀ i : Fin k, fe.pubVal i = (V (inp.buyers i)).val fe.cell.toSet)) ∧
      (∀ le ∈ res.2,
        le.cell.Valid ∧
        le.cell.toSet ⊆ (inp.cells le.origIdx).toSet ∧
        (le.cell.a ∈ inp.origEndpoints ∨ le.cell.a ∈ endSet) ∧
        (le.cell.b ∈ inp.origEndpoints ∨ le.cell.b ∈ endSet) ∧
        le.supp.Nonempty ∧
        (∀ c, 0 ≤ le.p c) ∧
        (∀ c, c ∉ le.supp → le.p c = 0) ∧
        (∑ c : Color, le.p c = 1) ∧
        (∀ i : Fin k, le.pubVal i = (V (inp.buyers i)).val le.cell.toSet) ∧
        activeMass inp V le.supp le.cell ≤ newMass) ∧
      (res.1.map (·.cell) ++ res.2.map (·.cell)).Pairwise
        (fun C₁ C₂ => Disjoint C₁.toSet C₂.toSet) ∧
      (⋃ C ∈ res.1.map (·.cell) ++ res.2.map (·.cell), C.toSet) =
        (⋃ s ∈ segs u, (mergeLeaves (fun l => (trees u l).1) s.l₁ s.l₂).toSet) ∧
      (∀ r : Fin D,
        let c_r := inp.momentColor r
        let i_r := inp.momentReader r
        (res.1.map (fun fe =>
          if fe.color = c_r then
            inp.rowScale i_r * inp.weightVal r fe.origIdx *
              (V (inp.buyers i_r)).val fe.cell.toSet
          else 0)).sum +
        (res.2.map (fun le =>
          le.p c_r * inp.rowScale i_r * inp.weightVal r le.origIdx *
            (V (inp.buyers i_r)).val le.cell.toSet)).sum =
        ((segs u).map (fun s =>
          ∑ l ∈ Finset.Icc s.l₁ s.l₂,
            p_grid u l c_r * inp.rowScale i_r * inp.weightVal r le_u.origIdx *
              (V (inp.buyers i_r)).val (trees u l).1.toSet)).sum))
    (fun u => k * (segs u).length)
    (fun u => by
      have hlu := hlive₁ _ (List.get_mem st₁.live u)
      rcases htrees u with ⟨hsub_u, _, hcontr_u⟩
      obtain ⟨_, hseg_u, hpw_u, _, _, _⟩ := decomposeRuns_spec (2 ^ ℓ) (isM u)
      refine spec_readAndClassifySegs inp V hsub_u hlu.2.1
        (hlu.2.2.1.imp id (fun h => Finset.mem_union_left _ h))
        (hlu.2.2.2.1.imp id (fun h => Finset.mem_union_left _ h))
        (fun l hlm => by
          have hmem : (⟨u, l⟩ : GridLeaf M_c L) ∈ marked := of_decide_eq_true hlm
          exact ⟨Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨⟨u, l⟩, hmem, by simp⟩),
            Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨⟨u, l⟩, hmem, by simp⟩)⟩)
        hlu.2.2.2.2.1 (hp_nn u) (hp_supp u) (hp_sum_univ u)
        (fun l hlf => hp_int u l (of_decide_eq_false hlf))
        (fun l₁ l₂ h12 hall => hp_run u l₁ l₂ h12 fun l h1 h2 => of_decide_eq_false (hall l h1 h2))
        (fun l => by
          have hact_sum : ∑ i ∈ activeReaders inp (st₁.live.get u).supp,
              inp.rowScale i * (st₁.live.get u).pubVal i =
              activeMass inp V (st₁.live.get u).supp (st₁.live.get u).cell :=
            Finset.sum_congr rfl fun i _ => by rw [hlu.2.2.2.2.2.2.2.2.1 i]
          calc activeMass inp V (st₁.live.get u).supp (trees u l).1
              ≤ ((3 / 4 : ℝ) ^ ℓ) * ∑ i ∈ activeReaders inp (st₁.live.get u).supp,
                  inp.rowScale i * (st₁.live.get u).pubVal i := hcontr_u l
            _ ≤ ((3 / 4 : ℝ) ^ ℓ) * massBound := by
                rw [hact_sum]
                exact mul_le_mul_of_nonneg_left hlu.2.2.2.2.2.2.2.2.2
                  (pow_nonneg (by norm_num) ℓ))
        (segs u) hseg_u hpw_u)
  dsimp [RWTree.map]
  have hread_bud : (∑ u : Fin M_c, k * (segs u).length) + 0 ≤ 5 * k * D := by
    calc (∑ u : Fin M_c, k * (segs u).length) + 0
        = k * ∑ u : Fin M_c, (segs u).length := by rw [Nat.add_zero, ← Finset.mul_sum]
      _ ≤ k * (5 * D) := Nat.mul_le_mul_left k hsegs_tot
      _ = 5 * k * D := by ring
  refine (hread_all.bind (q₂ := 0) fun segResults hsegRes => .pure ?_).mono_budget hread_bud
  -- Step 4: Verify `StateValid` and `newBounds.card ≤ st.newBounds.card + 4 * D`
  have hsegs_union_u : ∀ u : Fin M_c,
      (⋃ s ∈ segs u, (mergeLeaves (fun l => (trees u l).1) s.l₁ s.l₂).toSet) =
        (st₁.live.get u).cell.toSet := by
    intro u
    have hsub_u := (htrees u).1
    obtain ⟨_, _, _, hcov_u, _, _⟩ := decomposeRuns_spec (2 ^ ℓ) (isM u)
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨s, _, hxs⟩
      exact contiguous_subset_parent hsub_u s.hle hxs
    · intro hx
      let l0 : Fin (2 ^ ℓ) := ⟨0, Nat.two_pow_pos ℓ⟩
      let llast : Fin (2 ^ ℓ) := ⟨2 ^ ℓ - 1, Nat.sub_lt (Nat.two_pow_pos ℓ) Nat.one_pos⟩
      have h0_le : l0 ≤ llast := Fin.le_def.mpr (Nat.zero_le _)
      rw [← contiguous_full_merge hsub_u, (mergeLeaves_toSet_and_val hsub_u h0_le).1] at hx
      simp only [Set.mem_iUnion] at hx
      rcases hx with ⟨l, _, hxl⟩
      obtain ⟨s, hs, hls⟩ := hcov_u l
      refine ⟨s, hs, ?_⟩
      rw [(mergeLeaves_toSet_and_val hsub_u s.hle).1]
      exact Set.mem_iUnion₂.mpr ⟨l, hls, hxl⟩
  have hlive₁_pw : (st₁.live.map (·.cell)).Pairwise (fun C₁ C₂ => Disjoint C₁.toSet C₂.toSet) :=
    (List.pairwise_append.mp hdisj₁).2.1
  have hU_disj : Pairwise (fun u₁ u₂ : Fin M_c =>
      Disjoint (st₁.live.get u₁).cell.toSet (st₁.live.get u₂).cell.toSet) := by
    intro u₁ u₂ hne
    have hpw_get := list_pairwise_get_ne (fun _ _ h => Disjoint.symm h) hlive₁_pw
      (u₁.cast (List.length_map _).symm) (u₂.cast (List.length_map _).symm)
      (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
    simpa using hpw_get
  set comb := concatFinPairs M_c segResults
  have hcomb_base := concatFinPairs_spec
    (fun fe : FrozenEntry k M₀ Color => fe.cell)
    (fun le : LiveEntry k M₀ Color => le.cell)
    (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ))
    M_c segResults (fun u => (st₁.live.get u).cell.toSet)
    (fun u => ⟨(hsegRes u).2.2.1, (hsegRes u).2.2.2.1.trans (hsegs_union_u u)⟩)
    hU_disj
  rcases hcomb_base with ⟨hmem_f, hmem_l, hcomb_pw, hcomb_union, _, _⟩
  have hlive₁_union :
      (⋃ u : Fin M_c, (st₁.live.get u).cell.toSet) =
      (⋃ C ∈ st₁.live.map (·.cell), C.toSet) := by
    ext x
    simp only [Set.mem_iUnion, List.mem_map]
    constructor
    · rintro ⟨u, hxu⟩
      exact ⟨(st₁.live.get u).cell, ⟨st₁.live.get u, List.get_mem _ u, rfl⟩, hxu⟩
    · rintro ⟨_, ⟨le, hle, rfl⟩, hx⟩
      obtain ⟨u, rfl⟩ := List.mem_iff_get.mp hle
      exact ⟨u, hx⟩
  have hfroz_disj_comb :
      ∀ C₁ ∈ st₁.frozen.map (·.cell),
      ∀ C₂ ∈ comb.1.map (·.cell) ++ comb.2.map (·.cell),
        Disjoint C₁.toSet C₂.toSet := by
    intro C₁ hC₁ C₂ hC₂
    have hC₂_sub : C₂.toSet ⊆ ⋃ C ∈ st₁.live.map (·.cell), C.toSet := by
      have h := subset_list_biUnion ChartCell.toSet hC₂
      rwa [hcomb_union, hlive₁_union] at h
    have hdisj_U : Disjoint C₁.toSet (⋃ C ∈ st₁.live.map (·.cell), C.toSet) := by
      rw [Set.disjoint_iUnion₂_right]
      intro C hC
      exact (List.pairwise_append.mp hdisj₁).2.2 C₁ hC₁ C hC
    exact hdisj_U.mono_right hC₂_sub
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- Frozen entries valid
    intro fe hfe
    rcases List.mem_append.mp hfe with h_old | h_new
    · obtain ⟨g1, g2, g3, g4, g5⟩ := hfroz₁ fe h_old
      exact ⟨g1, g2, g3.imp id (fun h => Finset.mem_union_left _ h),
        g4.imp id (fun h => Finset.mem_union_left _ h), g5⟩
    · obtain ⟨u, hu⟩ := hmem_f fe h_new
      exact (hsegRes u).1 fe hu
  · -- Live entries valid
    intro le hle
    obtain ⟨u, hu⟩ := hmem_l le hle
    exact (hsegRes u).2.1 le hu
  · -- `newBounds ⊆ [0, 1]`
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact hbounds₁ x hx1
    · rcases Finset.mem_biUnion.mp hx2 with ⟨⟨u, l⟩, _, hpair⟩
      have hval_l := ((htrees u).1).1 l
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
      rcases hpair with rfl | rfl
      · exact ⟨hval_l.1, le_trans hval_l.2.1 hval_l.2.2⟩
      · exact ⟨le_trans hval_l.1 hval_l.2.1, hval_l.2.2⟩
  · -- All state cells pairwise disjoint
    unfold stateAllCells; dsimp
    rw [List.map_append, List.append_assoc]
    exact List.pairwise_append.mpr ⟨(List.pairwise_append.mp hdisj₁).1, hcomb_pw, hfroz_disj_comb⟩
  · -- Union of all state cells equals `inp.chartSet`
    unfold stateAllCells; dsimp
    rw [List.map_append, List.append_assoc, list_biUnion_append ChartCell.toSet,
        hcomb_union, hlive₁_union, ← list_biUnion_append ChartCell.toSet]
    exact hunion₁
  · -- Exact moment conservation via Lemma A.6 (`hp_vec`)
    intro r
    let c_r := inp.momentColor r
    let i_r := inp.momentReader r
    let v_r := V (inp.buyers i_r)
    have hcomb_mom := concatFinPairs_spec
      (fun fe : FrozenEntry k M₀ Color => fe.cell)
      (fun le : LiveEntry k M₀ Color => le.cell)
      (fun fe =>
        if fe.color = c_r then
          inp.rowScale i_r * inp.weightVal r fe.origIdx * v_r.val fe.cell.toSet
        else 0)
      (fun le =>
        le.p c_r * inp.rowScale i_r * inp.weightVal r le.origIdx * v_r.val le.cell.toSet)
      M_c segResults (fun u => (st₁.live.get u).cell.toSet)
      (fun u => ⟨(hsegRes u).2.2.1, (hsegRes u).2.2.2.1.trans (hsegs_union_u u)⟩)
      hU_disj
    have hvec_eval : ∀ (u : Fin M_c) (l : Fin (2 ^ ℓ)) (q : Color → ℝ),
        (∀ c, c ∉ allowed u → q c = 0) →
        (∑ c ∈ allowed u, (q c • vec u l c)) r =
          q c_r * inp.rowScale i_r * inp.weightVal r (st₁.live.get u).origIdx *
            v_r.val (trees u l).1.toSet := by
      intro u l q hq_supp
      rw [Finset.sum_apply]
      by_cases hcr : c_r ∈ allowed u
      · rw [Finset.sum_eq_single c_r]
        · have hact_ir : i_r ∈ activeReaders inp (st₁.live.get u).supp := by
            simp only [activeReaders, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨r, rfl, hcr⟩
          have heval_ir : (trees u l).2 i_r = v_r.val (trees u l).1.toSet :=
            (htrees u).2.1 l i_r hact_ir
          dsimp [vec, c_r, i_r, v_r]
          rw [ite_eq_left_iff.mpr (fun h => False.elim (h rfl)), heval_ir]
          ring
        · intro c _ hne
          dsimp [vec, c_r] at hne ⊢
          rw [ite_eq_right_iff.mpr (fun h => False.elim (hne h)), mul_zero]
        · intro h; exact False.elim (h hcr)
      · rw [Finset.sum_eq_zero]
        · rw [hq_supp c_r hcr]; ring
        · intro c hc
          have hne : c ≠ c_r := fun h => hcr (h ▸ hc)
          dsimp [vec, c_r] at hne ⊢
          rw [ite_eq_right_iff.mpr (fun h => False.elim (hne h)), mul_zero]
    have hvec_r := congrFun hp_vec r
    simp only [Finset.sum_apply] at hvec_r
    have hlhs_eq :
        (∑ u : Fin M_c, ∑ l : Fin (2 ^ ℓ), (∑ c ∈ allowed u, p_grid u l c • vec u l c) r) =
        ∑ u : Fin M_c, ∑ l : Fin (2 ^ ℓ),
          p_grid u l c_r * inp.rowScale i_r * inp.weightVal r (st₁.live.get u).origIdx *
            v_r.val (trees u l).1.toSet :=
      Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun l _ => hvec_eval u l (p_grid u l) (hp_supp u l)
    have hrhs_eq :
        (∑ u : Fin M_c, ∑ l : Fin (2 ^ ℓ), (∑ c ∈ allowed u, p₀ u c • vec u l c) r) =
        (st₁.live.map (fun le =>
          le.p c_r * inp.rowScale i_r * inp.weightVal r le.origIdx *
            v_r.val le.cell.toSet)).sum := by
      rw [← list_sum_fin_get _ st₁.live]
      refine Finset.sum_congr rfl fun u _ => ?_
      have h1 :
          (∑ l : Fin (2 ^ ℓ), (∑ c ∈ allowed u, p₀ u c • vec u l c) r) =
          ∑ l : Fin (2 ^ ℓ),
            (p₀ u c_r * inp.rowScale i_r * inp.weightVal r (st₁.live.get u).origIdx) *
              v_r.val (trees u l).1.toSet :=
        Finset.sum_congr rfl fun l _ => hvec_eval u l (p₀ u) (h_ok.2.2.1 u)
      rw [h1, ← Finset.mul_sum]
      have hsub_u := (htrees u).1
      let l0 : Fin (2 ^ ℓ) := ⟨0, Nat.two_pow_pos ℓ⟩
      let llast : Fin (2 ^ ℓ) := ⟨2 ^ ℓ - 1, Nat.sub_lt (Nat.two_pow_pos ℓ) Nat.one_pos⟩
      have h0_le : l0 ≤ llast := Fin.le_def.mpr (Nat.zero_le _)
      have hIcc_univ : Finset.Icc l0 llast = Finset.univ := by
        ext l
        simp only [Finset.mem_Icc, Finset.mem_univ, iff_true, Fin.le_def, l0, llast]
        have := l.isLt
        omega
      have hval_tot : (∑ l : Fin (2 ^ ℓ), v_r.val (trees u l).1.toSet) =
          v_r.val (st₁.live.get u).cell.toSet := by
        rw [← hIcc_univ, ← (mergeLeaves_toSet_and_val hsub_u h0_le).2 v_r,
            contiguous_full_merge hsub_u]
      rw [hval_tot]
    simp only [Finset.sum_apply] at hlhs_eq hrhs_eq
    rw [hlhs_eq, hrhs_eq] at hvec_r
    dsimp only [c_r, i_r, v_r] at hcomb_mom hvec_r ⊢
    rw [List.map_append, List.sum_append, add_assoc, hcomb_mom.2.2.2.2.1, hcomb_mom.2.2.2.2.2,
        ← Finset.sum_add_distrib]
    have hsum_u_eq :
        (∑ u : Fin M_c,
          (((segResults u).1.map (fun fe =>
              if fe.color = inp.momentColor r then
                inp.rowScale (inp.momentReader r) * inp.weightVal r fe.origIdx *
                  (V (inp.buyers (inp.momentReader r))).val fe.cell.toSet
              else 0)).sum +
           ((segResults u).2.map (fun le =>
              le.p (inp.momentColor r) * inp.rowScale (inp.momentReader r) *
                inp.weightVal r le.origIdx *
                (V (inp.buyers (inp.momentReader r))).val le.cell.toSet)).sum)) =
        ∑ u : Fin M_c, ∑ l : Fin (2 ^ ℓ),
          p_grid u l (inp.momentColor r) * inp.rowScale (inp.momentReader r) *
            inp.weightVal r (st₁.live.get u).origIdx *
            (V (inp.buyers (inp.momentReader r))).val (trees u l).1.toSet := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [(hsegRes u).2.2.2.2 r]
      obtain ⟨_, _, hpw_u, hcov_u, _, _⟩ := decomposeRuns_spec (2 ^ ℓ) (isM u)
      exact sum_segs_Icc_eq_univ (segs u) hpw_u hcov_u _
    rw [hsum_u_eq, hvec_r]
    exact hmom₁ r
  · -- Bound `newBounds.card ≤ st.newBounds.card + 4 * D`
    rw [← hnb₁]
    have hme_card : markedEnds.card ≤ 4 * D := by
      calc markedEnds.card
          ≤ ∑ gl ∈ marked, ({(trees gl.1 gl.2).1.a, (trees gl.1 gl.2).1.b} : Finset ℝ).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _gl ∈ marked, 2 := by
            refine Finset.sum_le_sum fun gl _ => ?_
            calc ({(trees gl.1 gl.2).1.a, (trees gl.1 gl.2).1.b} : Finset ℝ).card
                ≤ ({(trees gl.1 gl.2).1.b} : Finset ℝ).card + 1 := Finset.card_insert_le _ _
              _ = 2 := by simp
        _ = 2 * marked.card := by simp [Nat.mul_comm]
        _ ≤ 2 * (2 * D) := Nat.mul_le_mul_left 2 hmarked_card
        _ = 4 * D := by ring
    calc (st₁.newBounds ∪ markedEnds).card
        ≤ st₁.newBounds.card + markedEnds.card := Finset.card_union_le _ _
      _ ≤ st₁.newBounds.card + 4 * D := Nat.add_le_add_left hme_card _

/-! ### Iterating Blocks & Lemma A.5 — Log-Free Bound (Lines 1317–1319 & 1375–1388) -/

/-- Iterate `B` successive depth-`ℓ` private-grid blocks. -/
private noncomputable def iterateLogFreeBlocks {n k M₀ D : ℕ} {Color : Type}
    [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (ℓ : ℕ) :
    ℕ → RoundingState k M₀ Color → RWTree n (RoundingState k M₀ Color)
  | 0, st => .pure st
  | b + 1, st => (privateGridBlock inp ℓ st).bind (iterateLogFreeBlocks inp ℓ b)

private lemma spec_iterateLogFreeBlocks {n k M₀ D : ℕ} {Color : Type}
    [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (V : Fin n → CakeValuation)
    {R : ℕ} (hR : ∀ c : Color, (inp.readersOfColor c).card ≤ R) (ℓ : ℕ) :
    ∀ (B : ℕ) {massBound : ℝ} {st : RoundingState k M₀ Color},
      StateValid inp V massBound st →
      RWTree.Spec V
        (fun st' =>
          StateValid inp V (((3 / 4 : ℝ) ^ (B * ℓ)) * massBound) st' ∧
          st'.newBounds.card ≤ st.newBounds.card + 4 * B * D)
        (B * (4 * D * R * (2 ^ ℓ) + 5 * k * D))
        (iterateLogFreeBlocks inp ℓ B st)
  | 0, _, st, hst => by
      simp only [iterateLogFreeBlocks, zero_mul, pow_zero, one_mul, mul_zero, add_zero]
      exact .pure ⟨hst, le_rfl⟩
  | b + 1, massBound, st, hst => by
      dsimp [iterateLogFreeBlocks]
      let q_blk := 4 * D * R * (2 ^ ℓ) + 5 * k * D
      have hbud : q_blk + b * q_blk ≤ (b + 1) * q_blk := by ring_nf; omega
      refine ((spec_privateGridBlock inp V hR ℓ hst).bind fun st₁ hst₁ => ?_).mono_budget hbud
      refine (spec_iterateLogFreeBlocks inp V hR ℓ b hst₁.1).mono_post ?_
      rintro st' ⟨hv', hcard'⟩
      have hpow : ((3 / 4 : ℝ) ^ (b * ℓ)) * (((3 / 4 : ℝ) ^ ℓ) * massBound) =
          ((3 / 4 : ℝ) ^ ((b + 1) * ℓ)) * massBound := by
        rw [← mul_assoc, ← pow_add]
        have hexp : b * ℓ + ℓ = (b + 1) * ℓ := by ring
        rw [hexp]
      rw [hpow] at hv'
      refine ⟨hv', ?_⟩
      have hmul : 4 * (b + 1) * D = 4 * D + 4 * b * D := by ring
      omega

/-- Private bisection tree depth `ℓ = max 1 ⌊c_exp * log₂(k) / 2⌋₊` for the log-free bound
(line 1375: `ℓ = max{1, ⌊c log₂(k) / 2⌋}`). -/
noncomputable def logFreeTreeDepth (c_exp : ℝ) (k : ℕ) : ℕ :=
  max 1 ⌊c_exp * (Real.log (k : ℝ) / Real.log 2) / 2⌋₊

lemma logFreeTreeDepth_pos (c_exp : ℝ) (k : ℕ) : 1 ≤ logFreeTreeDepth c_exp k :=
  le_max_left 1 _

/-- Constant upper bound on the number of depth-`ℓ` private-grid blocks needed when
`D ≤ k^{B_deg}` and `1 / e ≤ k^{B_err}` (`c_exp > 0`), depending only on `(c_exp, B_deg, B_err)`. -/
noncomputable def logFreeBlockCount (c_exp B_deg B_err : ℝ) : ℕ :=
  ⌈16 * (3 + max B_deg 0 + max B_err 0) / c_exp⌉₊

/-- Explicit query-complexity constant `C_2(c_exp, B_deg, B_err)` for the log-free bound of
Lemma A.5 (`≤ C_2 * k * D` queries). -/
noncomputable def logFreeQueryConstant (c_exp B_deg B_err : ℝ) : ℕ :=
  17 * logFreeBlockCount c_exp B_deg B_err

/-- Explicit public-boundary constant `C_3(c_exp, B_deg, B_err)` for the log-free bound of
Lemma A.5 (`≤ C_3 * D` new public boundaries). -/
noncomputable def logFreeBoundaryConstant (c_exp B_deg B_err : ℝ) : ℕ :=
  4 * logFreeBlockCount c_exp B_deg B_err

/-- Complete log-free Robertson–Webb moment-rounding procedure for Lemma A.5 (lines 1375–1388). -/
noncomputable def roundMomentsLogFree {n k M₀ D : ℕ} {Color : Type}
    [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color) (c_exp e : ℝ) :
    RWTree n (MomentRoundingResult k M₀ Color) :=
  let ℓ := logFreeTreeDepth c_exp k
  let T := generalRoundingDepth k D e
  let numBlocks := (T + ℓ - 1) / ℓ
  (iterateLogFreeBlocks inp ℓ numBlocks (initRoundingState inp)).bind
    (finalizeRoundingState inp)

/-- Structural block-parameterized specification of `roundMomentsLogFree`: valid for any reader cap
`R`, any `c_exp`, and any `0 < e < 1` (before specializing to `R ≤ k^{1 - c_exp}` and polynomial
`D, 1 / e`). -/
theorem spec_roundMomentsLogFree_blocks {n k M₀ D : ℕ} {Color : Type}
    [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color)
    (V : Fin n → CakeValuation) (hcompat : inp.Compatible V)
    {R : ℕ} (hR : ∀ c : Color, (inp.readersOfColor c).card ≤ R)
    (c_exp : ℝ) {e : ℝ} (he_pos : 0 < e) (he_lt : e < 1) :
    let ℓ := logFreeTreeDepth c_exp k
    let numBlocks := (generalRoundingDepth k D e + ℓ - 1) / ℓ
    RWTree.Spec V
      (fun res =>
        inp.ValidResult V e res ∧
        res.newBoundaries.card ≤ 4 * numBlocks * D)
      (numBlocks * (4 * D * R * (2 ^ ℓ) + 9 * k * D))
      (roundMomentsLogFree inp c_exp e) := by
  set ℓ := logFreeTreeDepth c_exp k
  set T := generalRoundingDepth k D e
  set numBlocks := (T + ℓ - 1) / ℓ
  have hℓ_pos : 1 ≤ ℓ := logFreeTreeDepth_pos c_exp k
  have hT_le : T ≤ numBlocks * ℓ := by
    let m := T + ℓ - 1
    have hdiv : numBlocks * ℓ + m % ℓ = m := by
      dsimp [numBlocks, m]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod (T + ℓ - 1) ℓ
    have hmod : m % ℓ < ℓ := Nat.mod_lt m (by omega)
    dsimp [m] at hdiv hmod
    omega
  have hpow_le1 : ∀ d : ℕ, ((3 / 4 : ℝ) ^ d) ≤ 1 := by
    intro d
    induction d with
    | zero => norm_num
    | succ d ih =>
        rw [pow_succ]
        have hnn : 0 ≤ ((3 / 4 : ℝ) ^ d) := pow_nonneg (by norm_num) d
        linarith
  have hpow_anti : ((3 / 4 : ℝ) ^ (numBlocks * ℓ)) ≤ ((3 / 4 : ℝ) ^ T) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hT_le
    rw [hd, pow_add]
    have hd1 := hpow_le1 d
    have hT_nn : 0 ≤ ((3 / 4 : ℝ) ^ T) := pow_nonneg (by norm_num) T
    calc ((3 / 4 : ℝ) ^ T) * ((3 / 4 : ℝ) ^ d)
        ≤ ((3 / 4 : ℝ) ^ T) * 1 := mul_le_mul_of_nonneg_left hd1 hT_nn
      _ = ((3 / 4 : ℝ) ^ T) := mul_one _
  have hinit := stateValid_init inp V hcompat
  have hiter := spec_iterateLogFreeBlocks inp V hR ℓ numBlocks hinit
  have hinit_nb : (initRoundingState inp).newBounds.card = 0 := rfl
  rw [hinit_nb, zero_add] at hiter
  unfold roundMomentsLogFree
  have hbud_outer :
      numBlocks * (4 * D * R * (2 ^ ℓ) + 5 * k * D) + k * (4 * numBlocks * D) ≤
        numBlocks * (4 * D * R * (2 ^ ℓ) + 9 * k * D) := by
    exact le_of_eq (by ring)
  refine (hiter.bind (q₂ := k * (4 * numBlocks * D)) fun st_end hst_end => ?_).mono_budget
    hbud_outer
  rcases hst_end with ⟨hvalid_end, hnb_end⟩
  have hmass_nn : 0 ≤ ((3 / 4 : ℝ) ^ (numBlocks * ℓ)) * (k : ℝ) :=
    mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg k)
  have herr_le : (D : ℝ) * (((3 / 4 : ℝ) ^ (numBlocks * ℓ)) * (k : ℝ)) ≤ e := by
    have h1 : (D : ℝ) * (k : ℝ) * ((3 / 4 : ℝ) ^ T) ≤ e :=
      mass_after_generalRoundingDepth inp.k_pos inp.hD_pos he_pos he_lt
    have hDk_nn : 0 ≤ (D : ℝ) * (k : ℝ) :=
      mul_nonneg (Nat.cast_nonneg D) (Nat.cast_nonneg k)
    have h2 : (D : ℝ) * (k : ℝ) * ((3 / 4 : ℝ) ^ (numBlocks * ℓ)) ≤
        (D : ℝ) * (k : ℝ) * ((3 / 4 : ℝ) ^ T) :=
      mul_le_mul_of_nonneg_left hpow_anti hDk_nn
    linarith
  have hfin := (spec_finalizeRoundingState inp V hmass_nn herr_le hvalid_end).mono_budget
    (Nat.mul_le_mul_left k hnb_end)
  refine hfin.mono_post ?_
  rintro res ⟨hres_valid, hres_nb⟩
  rw [hres_nb]
  exact ⟨hres_valid, hnb_end⟩

/-- Key private-tree incidence bound (line 1376–1377): when `1 ≤ k`, `0 < c_exp`, and
`(R : ℝ) ≤ (k : ℝ) ^ (1 - c_exp)`, we have `R * 2 ^ (logFreeTreeDepth c_exp k) ≤ 2 * k`. -/
private lemma readers_mul_two_pow_logFreeTreeDepth_le
    {k R : ℕ} (hk : 1 ≤ k) {c_exp : ℝ} (hc_pos : 0 < c_exp)
    (hR : (R : ℝ) ≤ (k : ℝ) ^ (1 - c_exp)) :
    R * (2 ^ logFreeTreeDepth c_exp k) ≤ 2 * k := by
  suffices hreal : ((R * (2 ^ logFreeTreeDepth c_exp k) : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) from
    Nat.cast_le.mp hreal
  push_cast
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk1
  have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set u := c_exp * (Real.log (k : ℝ) / Real.log 2) / 2
  have hu_nn : 0 ≤ u := by
    dsimp [u]
    exact div_nonneg (mul_nonneg hc_pos.le (div_nonneg hlogk_nn hlog2_pos.le)) (by norm_num)
  set m := ⌊u⌋₊
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · -- Case `⌊u⌋₊ = 0`: `logFreeTreeDepth c_exp k = 1` and `(R : ℝ) ≤ k^{1 - c_exp} ≤ k`
    have hdepth : logFreeTreeDepth c_exp k = 1 := by
      change max 1 m = 1
      rw [hm0]
      simp
    rw [hdepth, pow_one]
    have hrpow_le_k : (k : ℝ) ^ (1 - c_exp) ≤ (k : ℝ) := by
      rw [Real.rpow_def_of_pos hk_pos]
      calc Real.exp (Real.log (k : ℝ) * (1 - c_exp))
          ≤ Real.exp (Real.log (k : ℝ) * 1) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hlogk_nn)
        _ = (k : ℝ) := by rw [mul_one, Real.exp_log hk_pos]
    linarith
  · -- Case `1 ≤ ⌊u⌋₊`: `logFreeTreeDepth c_exp k = m` and `2^m ≤ k^{c_exp / 2}`
    have hdepth : logFreeTreeDepth c_exp k = m := max_eq_right hm_pos
    rw [hdepth]
    have hm_le_u : (m : ℝ) ≤ u := Nat.floor_le hu_nn
    have hm_log2 : (m : ℝ) * Real.log 2 ≤ Real.log (k : ℝ) * (c_exp / 2) := by
      have hmul := mul_le_mul_of_nonneg_right hm_le_u hlog2_pos.le
      have hu_simp : u * Real.log 2 = Real.log (k : ℝ) * (c_exp / 2) := by
        dsimp [u]
        have hne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
        field_simp [hne]
      linarith
    have h2pow_le : ((2 : ℝ) ^ m) ≤ Real.exp (Real.log (k : ℝ) * (c_exp / 2)) := by
      have h2_exp : ((2 : ℝ) ^ m) = Real.exp ((m : ℝ) * Real.log 2) := by
        calc ((2 : ℝ) ^ m)
            = (Real.exp (Real.log 2)) ^ m := by rw [Real.exp_log (by norm_num)]
          _ = Real.exp ((m : ℝ) * Real.log 2) := (Real.exp_nat_mul (Real.log 2) m).symm
      rw [h2_exp]
      exact Real.exp_le_exp.mpr hm_log2
    have hR_exp : (R : ℝ) ≤ Real.exp (Real.log (k : ℝ) * (1 - c_exp)) := by
      rwa [Real.rpow_def_of_pos hk_pos] at hR
    have hprod_le :
        (R : ℝ) * ((2 : ℝ) ^ m) ≤ (k : ℝ) := by
      calc (R : ℝ) * ((2 : ℝ) ^ m)
          ≤ Real.exp (Real.log (k : ℝ) * (1 - c_exp)) *
              Real.exp (Real.log (k : ℝ) * (c_exp / 2)) :=
            mul_le_mul hR_exp h2pow_le (by positivity) (Real.exp_nonneg _)
        _ = Real.exp (Real.log (k : ℝ) * (1 - c_exp / 2)) := by
            rw [← Real.exp_add]
            congr 1
            ring
        _ ≤ Real.exp (Real.log (k : ℝ) * 1) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hlogk_nn)
        _ = (k : ℝ) := by rw [mul_one, Real.exp_log hk_pos]
    linarith

/-- Under `1 ≤ k`, `0 < e < 1`, and `1 / e ≤ (k : ℝ) ^ B_err`, we automatically have `2 ≤ k`
(since `k = 1` would give `1 < 1 / e ≤ 1 ^ B_err = 1`). -/
private lemma two_le_k_of_inv_err_le_rpow {k : ℕ} (hk : 1 ≤ k)
    {e B_err : ℝ} (he_pos : 0 < e) (he_lt : e < 1)
    (herr : 1 / e ≤ (k : ℝ) ^ B_err) : 2 ≤ k := by
  by_contra hlt
  have hk_eq : k = 1 := by omega
  subst hk_eq
  have h1 : ((1 : ℕ) : ℝ) ^ B_err = 1 := by
    push_cast
    rw [Real.rpow_def_of_pos zero_lt_one, Real.log_one, zero_mul, Real.exp_zero]
  rw [h1] at herr
  have hgt : 1 < 1 / e := (one_lt_div he_pos).mpr he_lt
  linarith

/-- Constant block-count bound (line 1386–1387): when `2 ≤ k`, `1 ≤ D`, `0 < c_exp`, `0 < e < 1`,
`(D : ℝ) ≤ (k : ℝ) ^ B_deg`, and `1 / e ≤ (k : ℝ) ^ B_err`, the number of depth-`ℓ` blocks
`(generalRoundingDepth k D e + ℓ - 1) / ℓ` is at most `logFreeBlockCount c_exp B_deg B_err`. -/
private lemma numBlocks_le_logFreeBlockCount
    {k D : ℕ} (hk2 : 2 ≤ k) (hD : 1 ≤ D)
    {c_exp B_deg B_err e : ℝ} (hc_pos : 0 < c_exp)
    (he_pos : 0 < e) (he_lt : e < 1)
    (hD_poly : (D : ℝ) ≤ (k : ℝ) ^ B_deg)
    (he_poly : 1 / e ≤ (k : ℝ) ^ B_err) :
    let ℓ := logFreeTreeDepth c_exp k
    (generalRoundingDepth k D e + ℓ - 1) / ℓ ≤ logFreeBlockCount c_exp B_deg B_err := by
  set ℓ := logFreeTreeDepth c_exp k
  set T := generalRoundingDepth k D e
  set B := logFreeBlockCount c_exp B_deg B_err
  have hℓ_pos : 1 ≤ ℓ := logFreeTreeDepth_pos c_exp k
  suffices hT_le : T ≤ B * ℓ by
    have hlt : T + ℓ - 1 < (B + 1) * ℓ := by
      have hsucc : (B + 1) * ℓ = B * ℓ + ℓ := Nat.succ_mul B ℓ
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr hlt)
  suffices hT_real : (T : ℝ) ≤ ((B * ℓ : ℕ) : ℝ) from Nat.cast_le.mp hT_real
  push_cast
  have hk_real2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.add_one_le_exp 1
    linarith
  have hlog2_le_logk : Real.log 2 ≤ Real.log (k : ℝ) :=
    Real.log_le_log (by norm_num) hk_real2
  have hlogk_nn : 0 ≤ Real.log (k : ℝ) := le_trans hlog2_pos.le hlog2_le_logk
  set Lk := Real.log (k : ℝ) / Real.log 2
  have hLk_ge1 : 1 ≤ Lk := (one_le_div hlog2_pos).mpr hlog2_le_logk
  have hlogk_le_Lk : Real.log (k : ℝ) ≤ Lk := by
    dsimp [Lk]
    rw [le_div_iff₀ hlog2_pos]
    calc Real.log (k : ℝ) * Real.log 2
        ≤ Real.log (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_le1 hlogk_nn
      _ = Real.log (k : ℝ) := mul_one _
  -- Step A: Upper bound `(T : ℝ) ≤ 4 * (3 + Bd + Be) * Lk`
  let Bd := max B_deg 0
  let Be := max B_err 0
  have hBd_nn : 0 ≤ Bd := le_max_right _ _
  have hBe_nn : 0 ≤ Be := le_max_right _ _
  have hD_exp : (D : ℝ) ≤ Real.exp (Real.log (k : ℝ) * Bd) := by
    rw [Real.rpow_def_of_pos hk_pos] at hD_poly
    exact le_trans hD_poly
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) hlogk_nn))
  have he_exp : 1 / e ≤ Real.exp (Real.log (k : ℝ) * Be) := by
    rw [Real.rpow_def_of_pos hk_pos] at he_poly
    exact le_trans he_poly
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) hlogk_nn))
  have harg_ge1 : 1 ≤ 2 * (k : ℝ) * (D : ℝ) / e := by
    have hnum : (1 : ℝ) ≤ 2 * (k : ℝ) * (D : ℝ) := by nlinarith
    have hinv_gt1 : 1 ≤ 1 / e := le_of_lt ((one_lt_div he_pos).mpr he_lt)
    have hdiv_eq : 2 * (k : ℝ) * (D : ℝ) / e = (2 * (k : ℝ) * (D : ℝ)) * (1 / e) := by ring
    rw [hdiv_eq]
    nlinarith
  have harg_le_exp :
      2 * (k : ℝ) * (D : ℝ) / e ≤ Real.exp (Real.log (k : ℝ) * (2 + Bd + Be)) := by
    have h2k_le : 2 * (k : ℝ) ≤ Real.exp (Real.log (k : ℝ) * 2) := by
      have hkk : 2 * (k : ℝ) ≤ (k : ℝ) * (k : ℝ) := by nlinarith
      have hexp2 : (k : ℝ) * (k : ℝ) = Real.exp (Real.log (k : ℝ) * 2) := by
        have hk_exp : (k : ℝ) = Real.exp (Real.log (k : ℝ)) := (Real.exp_log hk_pos).symm
        conv_lhs => rw [hk_exp]
        rw [← Real.exp_add]
        congr 1
        ring
      linarith
    have hdiv_eq : 2 * (k : ℝ) * (D : ℝ) / e = (2 * (k : ℝ)) * (D : ℝ) * (1 / e) := by ring
    rw [hdiv_eq]
    calc (2 * (k : ℝ)) * (D : ℝ) * (1 / e)
        ≤ Real.exp (Real.log (k : ℝ) * 2) * Real.exp (Real.log (k : ℝ) * Bd) *
            Real.exp (Real.log (k : ℝ) * Be) := by
          refine mul_le_mul ?_ he_exp (by positivity) (by positivity)
          exact mul_le_mul h2k_le hD_exp (by positivity) (Real.exp_nonneg _)
      _ = Real.exp (Real.log (k : ℝ) * (2 + Bd + Be)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
  have hlog_arg_nn : 0 ≤ Real.log (2 * (k : ℝ) * (D : ℝ) / e) := Real.log_nonneg harg_ge1
  have hlog_arg_le :
      Real.log (2 * (k : ℝ) * (D : ℝ) / e) ≤ (2 + Bd + Be) * Real.log (k : ℝ) := by
    calc Real.log (2 * (k : ℝ) * (D : ℝ) / e)
        ≤ Real.log (Real.exp (Real.log (k : ℝ) * (2 + Bd + Be))) :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one harg_ge1) harg_le_exp
      _ = (2 + Bd + Be) * Real.log (k : ℝ) := by rw [Real.log_exp]; ring
  have hceil_le :
      (⌈Real.log (2 * (k : ℝ) * (D : ℝ) / e)⌉₊ : ℝ) ≤ (3 + Bd + Be) * Lk := by
    have hlt1 := Nat.ceil_lt_add_one hlog_arg_nn
    have hcoef_nn : 0 ≤ 2 + Bd + Be := by linarith
    have hmul_Lk : (2 + Bd + Be) * Real.log (k : ℝ) ≤ (2 + Bd + Be) * Lk :=
      mul_le_mul_of_nonneg_left hlogk_le_Lk hcoef_nn
    linarith
  have hT_upper : (T : ℝ) ≤ 4 * (3 + Bd + Be) * Lk := by
    have hTeq : (T : ℝ) = 4 * (⌈Real.log (2 * (k : ℝ) * (D : ℝ) / e)⌉₊ : ℝ) := by
      dsimp [T, generalRoundingDepth]; push_cast; ring
    linarith
  -- Step B: Lower bound `c_exp * Lk / 4 ≤ (ℓ : ℝ)`
  have hℓ_lower : c_exp * Lk / 4 ≤ (ℓ : ℝ) := by
    let u := c_exp * Lk / 2
    have h1_le_ℓ : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ_pos
    have hfl_le_ℓ : (⌊u⌋₊ : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr (le_max_right 1 ⌊u⌋₊)
    rcases lt_or_ge u 2 with hu_lt2 | hu_ge2
    · have : c_exp * Lk / 4 < 1 := by dsimp [u] at hu_lt2; linarith
      linarith
    · have hfl_gt : u - 1 < (⌊u⌋₊ : ℝ) := Nat.sub_one_lt_floor u
      have : c_exp * Lk / 4 ≤ u - 1 := by dsimp [u] at hu_ge2 ⊢; linarith
      linarith
  -- Step C: Combine via `B = ⌈16 * (3 + Bd + Be) / c_exp⌉₊`
  have hB_lower : 16 * (3 + Bd + Be) / c_exp ≤ (B : ℝ) := Nat.le_ceil _
  have hB_coef_nn : 0 ≤ 16 * (3 + Bd + Be) / c_exp :=
    div_nonneg (by linarith) hc_pos.le
  have hℓ_lower_nn : 0 ≤ c_exp * Lk / 4 :=
    div_nonneg (mul_nonneg hc_pos.le (le_trans zero_le_one hLk_ge1)) (by norm_num)
  calc (T : ℝ)
      ≤ 4 * (3 + Bd + Be) * Lk := hT_upper
    _ = (16 * (3 + Bd + Be) / c_exp) * (c_exp * Lk / 4) := by
          have hc_ne : c_exp ≠ 0 := ne_of_gt hc_pos
          field_simp [hc_ne]
          ring
    _ ≤ (B : ℝ) * (ℓ : ℝ) :=
          mul_le_mul hB_lower hℓ_lower hℓ_lower_nn (le_trans hB_coef_nn hB_lower)

/-- **Lemma A.5 — Log-Free Query & Public-Boundary Bound (`res:A.5`, Appendix A.4, p. 25,
lines 1317–1319 & 1375–1388)**:
When every color appears in prescribed moments of at most `R` distinct readers with
`(R : ℝ) ≤ (k : ℝ) ^ (1 - c_exp)` (`0 < c_exp`) and `D, 1 / e` are polynomial in `k`
(`(D : ℝ) ≤ (k : ℝ) ^ B_deg`, `1 / e ≤ (k : ℝ) ^ B_err`, `0 < e < 1`),
`roundMomentsLogFree inp c_exp e` assigns the recorded chart to pairwise disjoint `IsCakeBundle`
pieces partitioning `inp.chartSet`, achieving error `≤ e` in all `D` prescribed moments while
using at most `C_2 * k * D` Robertson–Webb queries and creating at most `C_3 * D` new public
boundaries (all read in all `k` participating measures), for explicit constants
`C_2 = logFreeQueryConstant c_exp B_deg B_err` and
`C_3 = logFreeBoundaryConstant c_exp B_deg B_err` depending only on `(c_exp, B_deg, B_err)`. -/
theorem preserving_finitely_many_moments_log_free {n k M₀ D : ℕ} {Color : Type}
    [Fintype Color] [DecidableEq Color]
    (inp : RecordedMomentProblem n k M₀ D Color)
    (V : Fin n → CakeValuation) (hcompat : inp.Compatible V)
    {R : ℕ} (hR_card : ∀ c : Color, (inp.readersOfColor c).card ≤ R)
    {c_exp B_deg B_err : ℝ} (hc_pos : 0 < c_exp)
    (hR_pow : (R : ℝ) ≤ (k : ℝ) ^ (1 - c_exp))
    (hD_poly : (D : ℝ) ≤ (k : ℝ) ^ B_deg)
    {e : ℝ} (he_pos : 0 < e) (he_lt : e < 1)
    (he_poly : 1 / e ≤ (k : ℝ) ^ B_err) :
    RWTree.Spec V
      (fun res =>
        inp.ValidResult V e res ∧
        res.newBoundaries.card ≤ logFreeBoundaryConstant c_exp B_deg B_err * D)
      (logFreeQueryConstant c_exp B_deg B_err * k * D)
      (roundMomentsLogFree inp c_exp e) := by
  have hk2 : 2 ≤ k := two_le_k_of_inv_err_le_rpow inp.k_pos he_pos he_lt he_poly
  have hR_2pow : R * (2 ^ logFreeTreeDepth c_exp k) ≤ 2 * k :=
    readers_mul_two_pow_logFreeTreeDepth_le inp.k_pos hc_pos hR_pow
  have hB_le :
      (generalRoundingDepth k D e + logFreeTreeDepth c_exp k - 1) / logFreeTreeDepth c_exp k ≤
        logFreeBlockCount c_exp B_deg B_err :=
    numBlocks_le_logFreeBlockCount hk2 inp.hD_pos hc_pos he_pos he_lt hD_poly he_poly
  set ℓ := logFreeTreeDepth c_exp k
  set numBlocks := (generalRoundingDepth k D e + ℓ - 1) / ℓ
  set B := logFreeBlockCount c_exp B_deg B_err
  have hbase := spec_roundMomentsLogFree_blocks inp V hcompat hR_card c_exp he_pos he_lt
  have hper_blk : 4 * D * R * (2 ^ ℓ) + 9 * k * D ≤ 17 * k * D := by
    calc 4 * D * R * (2 ^ ℓ) + 9 * k * D
        = 4 * D * (R * (2 ^ ℓ)) + 9 * k * D := by ring
      _ ≤ 4 * D * (2 * k) + 9 * k * D :=
          Nat.add_le_add_right (Nat.mul_le_mul_left (4 * D) hR_2pow) _
      _ = 17 * k * D := by ring
  have hbud :
      numBlocks * (4 * D * R * (2 ^ ℓ) + 9 * k * D) ≤
        logFreeQueryConstant c_exp B_deg B_err * k * D := by
    calc numBlocks * (4 * D * R * (2 ^ ℓ) + 9 * k * D)
        ≤ B * (17 * k * D) := Nat.mul_le_mul hB_le hper_blk
      _ = (17 * B) * k * D := by ring
      _ = logFreeQueryConstant c_exp B_deg B_err * k * D := rfl
  refine (hbase.mono_post ?_).mono_budget hbud
  rintro res ⟨hvalid, hnb⟩
  refine ⟨hvalid, ?_⟩
  calc res.newBoundaries.card
      ≤ 4 * numBlocks * D := hnb
    _ ≤ 4 * B * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 4 hB_le)
    _ = logFreeBoundaryConstant c_exp B_deg B_err * D := rfl

/-- Convenience extraction for unscaled participating measures (`inp.rowScale = fun _ => 1`):
`ValidResult` directly bounds each Bochner moment integral error
`|∫_{piece_c} weight_r dV_{i_r} - ∫_{chart} rate_c * weight_r dV_{i_r}| ≤ e`. -/
lemma RecordedMomentProblem.ValidResult.moment_err_unscaled
    {n k M₀ D : ℕ} {Color : Type} [Fintype Color] [DecidableEq Color]
    {inp : RecordedMomentProblem n k M₀ D Color}
    {V : Fin n → CakeValuation} {e : ℝ} {res : MomentRoundingResult k M₀ Color}
    (hvalid : inp.ValidResult V e res) (hscale : ∀ i : Fin k, inp.rowScale i = 1)
    (r : Fin D) :
    |(∫ x in res.piece (inp.momentColor r),
        inp.weightFn r x ∂(V (inp.buyers (inp.momentReader r))).measure) -
     (∫ x in inp.chartSet,
        (inp.rateFn (inp.momentColor r) x * inp.weightFn r x)
          ∂(V (inp.buyers (inp.momentReader r))).measure)| ≤ e := by
  have h := hvalid.2.2.2.2.2.2.2.2.2 r
  rw [hscale (inp.momentReader r), one_mul, one_mul] at h
  exact h

end MomentRoundingCore

end LeanCubic.UpperBound

