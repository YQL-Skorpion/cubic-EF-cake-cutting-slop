import LeanCubic.Model
import LeanCubic.UpperBound.GraphDefs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Log

/-!
# Appendices B.1, B.3, B.4, and B.5: Core Division Algebra, Pairing, and Option Pricing

This module formalizes the algebraic, analytic, and combinatorial core of Appendix B of
*Optimal Query Complexity of Exact Envy-Free Cake Cutting*.
-/

namespace LeanCubic.UpperBound

open scoped BigOperators
open Set MeasureTheory

/-! ## Section B.1 (`sec:B.1`, pp. 27–28): Sequential Color Rates, Cramer Basis, and Prefix Tests -/

section SequentialColorRates

variable {Color : Type*}

/-- Sum `F_J = ∑_{j ∈ J} f_j` of step rates over waiting color set `J`. -/
def colorSum (J : Finset Color) (f : Color → ℝ) : ℝ :=
  ∑ j ∈ J, f j

/-- Normalized target rate `f_j / F_J` on waiting color set `J`, using the equal-fraction
convention `1 / |J|` when the denominator `F_J` vanishes (Section B.1, lines 1411–1415). -/
noncomputable def seqTargetRate (J : Finset Color) (f : Color → ℝ) (j : Color) : ℝ :=
  if colorSum J f = 0 then 1 / (J.card : ℝ) else f j / colorSum J f

/-- Next-color grant probability `p = f_c / F_J` (equal to `1 / |J|` when `F_J = 0`). -/
noncomputable def seqGrantProb (J : Finset Color) (c : Color) (f : Color → ℝ) : ℝ :=
  seqTargetRate J f c

/-- Updated waiting rate `φ_j = f_j / F_{J \ {c}}` for `j ∈ J \ {c}` (equal to `1 / |J \ {c}|`
when `F_{J \ {c}} = 0`). -/
noncomputable def seqNextRate [DecidableEq Color] (J : Finset Color) (c : Color)
    (f : Color → ℝ) (j : Color) : ℝ :=
  seqTargetRate (J.erase c) f j

lemma colorSum_nonneg {J : Finset Color} {f : Color → ℝ} (hf : ∀ l ∈ J, 0 ≤ f l) :
    0 ≤ colorSum J f :=
  Finset.sum_nonneg hf

lemma colorSum_eq_zero_iff {J : Finset Color} {f : Color → ℝ} (hf : ∀ l ∈ J, 0 ≤ f l) :
    colorSum J f = 0 ↔ ∀ l ∈ J, f l = 0 :=
  Finset.sum_eq_zero_iff_of_nonneg hf

lemma colorSum_erase_add [DecidableEq Color] {J : Finset Color} {c : Color} (hc : c ∈ J)
    (f : Color → ℝ) :
    colorSum (J.erase c) f + f c = colorSum J f :=
  Finset.sum_erase_add J f hc

lemma seqTargetRate_nonneg {J : Finset Color} {f : Color → ℝ} {j : Color}
    (hj : j ∈ J) (hf : ∀ l ∈ J, 0 ≤ f l) :
    0 ≤ seqTargetRate J f j := by
  unfold seqTargetRate
  split_ifs with h0
  · positivity
  · exact div_nonneg (hf j hj) (colorSum_nonneg hf)

lemma seqTargetRate_le_one {J : Finset Color} {f : Color → ℝ} {j : Color}
    (hj : j ∈ J) (hf : ∀ l ∈ J, 0 ≤ f l) :
    seqTargetRate J f j ≤ 1 := by
  unfold seqTargetRate
  split_ifs with h0
  · have hcard : (1 : ℝ) ≤ (J.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨j, hj⟩
    exact div_le_one_of_le₀ hcard (by positivity)
  · have hpos : 0 < colorSum J f :=
      lt_of_le_of_ne (colorSum_nonneg hf) (Ne.symm h0)
    have hle : f j ≤ colorSum J f :=
      Finset.single_le_sum hf hj
    exact (div_le_one hpos).mpr hle

lemma seqGrantProb_mem_Icc {J : Finset Color} {c : Color} {f : Color → ℝ}
    (hc : c ∈ J) (hf : ∀ l ∈ J, 0 ≤ f l) :
    seqGrantProb J c f ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨seqTargetRate_nonneg hc hf, seqTargetRate_le_one hc hf⟩

lemma seqNextRate_mem_Icc [DecidableEq Color] {J : Finset Color} {c j : Color} {f : Color → ℝ}
    (hj : j ∈ J.erase c) (hf : ∀ l ∈ J, 0 ≤ f l) :
    seqNextRate J c f j ∈ Set.Icc (0 : ℝ) 1 := by
  have hf' : ∀ l ∈ J.erase c, 0 ≤ f l := fun l hl => hf l (Finset.mem_of_mem_erase hl)
  exact ⟨seqTargetRate_nonneg hj hf', seqTargetRate_le_one hj hf'⟩

lemma sum_seqTargetRate_eq_one {J : Finset Color} (f : Color → ℝ)
    (hne : J.Nonempty) :
    ∑ j ∈ J, seqTargetRate J f j = 1 := by
  unfold seqTargetRate
  split_ifs with h0
  · have hcard : (J.card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr hne).ne'
    simp [Finset.sum_const, nsmul_eq_mul, hcard]
  · rw [← Finset.sum_div]
    exact div_self h0

/-- When only one waiting color `{c}` remains, its target rate is identically `1`, so taking the
entire remaining cake `C` matches the target rate exactly (Section B.1, line 1416). -/
lemma seqTargetRate_singleton (c : Color) (f : Color → ℝ) :
    seqTargetRate ({c} : Finset Color) f c = 1 := by
  unfold seqTargetRate colorSum
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one]
  split_ifs with h0
  · rfl
  · exact div_self h0

/-- Zero-denominator branch `F_J = 0`: both `(1 - p) φ_j` and the target rate equal `1 / |J|`
(Section B.1, lines 1414–1415). -/
lemma one_sub_seqGrantProb_mul_seqNextRate_of_sum_zero [DecidableEq Color]
    {J : Finset Color} {c j : Color} {f : Color → ℝ}
    (hc : c ∈ J) (hj : j ∈ J.erase c) (hf : ∀ l ∈ J, 0 ≤ f l)
    (h0 : colorSum J f = 0) :
    (1 - seqGrantProb J c f) * seqNextRate J c f j = 1 / (J.card : ℝ) ∧
    seqTargetRate J f j = 1 / (J.card : ℝ) := by
  have hall : ∀ l ∈ J, f l = 0 := (colorSum_eq_zero_iff hf).mp h0
  have h0' : colorSum (J.erase c) f = 0 :=
    Finset.sum_eq_zero fun l hl => hall l (Finset.mem_of_mem_erase hl)
  have hcardJ : (J.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨c, hc⟩).ne'
  have hcardE_pos : 0 < (J.erase c).card := Finset.card_pos.mpr ⟨j, hj⟩
  have hcardE : ((J.erase c).card : ℝ) ≠ 0 := by exact_mod_cast hcardE_pos.ne'
  have hcard_rel : ((J.erase c).card : ℝ) = (J.card : ℝ) - 1 := by
    have h1 : (J.erase c).card + 1 = J.card := Finset.card_erase_add_one hc
    have h1' : ((J.erase c).card : ℝ) + 1 = (J.card : ℝ) := by exact_mod_cast h1
    linarith
  unfold seqGrantProb seqNextRate seqTargetRate
  simp only [h0, h0', ↓reduceIte]
  refine ⟨?_, trivial⟩
  rw [hcard_rel]
  have hcardE' : (J.card : ℝ) - 1 ≠ 0 := by rwa [← hcard_rel]
  field_simp

/-- Vanishing-remainder branch `F_J > 0` and `F_{J \ {c}} = 0`: both `(1 - p) φ_j` and `f_j / F_J`
equal `0` (Section B.1, line 1415). -/
lemma one_sub_seqGrantProb_mul_seqNextRate_of_erase_sum_zero [DecidableEq Color]
    {J : Finset Color} {c j : Color} {f : Color → ℝ}
    (hc : c ∈ J) (hj : j ∈ J.erase c) (hf : ∀ l ∈ J, 0 ≤ f l)
    (hpos : 0 < colorSum J f) (h0' : colorSum (J.erase c) f = 0) :
    (1 - seqGrantProb J c f) * seqNextRate J c f j = 0 ∧
    seqTargetRate J f j = 0 := by
  have hf' : ∀ l ∈ J.erase c, 0 ≤ f l := fun l hl => hf l (Finset.mem_of_mem_erase hl)
  have hfj : f j = 0 := ((colorSum_eq_zero_iff hf').mp h0') j hj
  have hfc : f c = colorSum J f := by
    have hsum := colorSum_erase_add hc f
    linarith
  have hne : colorSum J f ≠ 0 := hpos.ne'
  unfold seqGrantProb seqTargetRate
  simp [hne, hfc, hfj]

/-- Positive-remainder branch `F_{J \ {c}} > 0`: `(1 - p) φ_j = f_j / F_J`. -/
lemma one_sub_seqGrantProb_mul_seqNextRate_of_erase_sum_pos [DecidableEq Color]
    {J : Finset Color} {c : Color} {f : Color → ℝ} (j : Color)
    (hc : c ∈ J) (hf : ∀ l ∈ J, 0 ≤ f l)
    (hpos' : 0 < colorSum (J.erase c) f) :
    (1 - seqGrantProb J c f) * seqNextRate J c f j = f j / colorSum J f := by
  have hsum := colorSum_erase_add hc f
  have hfc_nn : 0 ≤ f c := hf c hc
  have hpos : 0 < colorSum J f := by linarith
  have hne : colorSum J f ≠ 0 := hpos.ne'
  have hne' : colorSum (J.erase c) f ≠ 0 := hpos'.ne'
  unfold seqGrantProb seqNextRate seqTargetRate
  simp only [hne, hne', ↓reduceIte]
  have hsub : 1 - f c / colorSum J f = colorSum (J.erase c) f / colorSum J f := by
    rw [sub_eq_iff_eq_add, ← add_div, hsum, div_self hne]
  rw [hsub]
  field_simp

/-- Unified sequential rate update identity `(1 - p) φ_j = seqTargetRate J f j` across all three
denominator regimes (`F_J = 0`, `F_J > 0 ∧ F_{J \ {c}} = 0`, and `F_{J \ {c}} > 0`)
(Section B.1, lines 1414–1415). -/
theorem one_sub_seqGrantProb_mul_seqNextRate [DecidableEq Color]
    {J : Finset Color} {c j : Color} {f : Color → ℝ}
    (hc : c ∈ J) (hj : j ∈ J.erase c) (hf : ∀ l ∈ J, 0 ≤ f l) :
    (1 - seqGrantProb J c f) * seqNextRate J c f j = seqTargetRate J f j := by
  by_cases h0 : colorSum J f = 0
  · obtain ⟨h1, h2⟩ := one_sub_seqGrantProb_mul_seqNextRate_of_sum_zero hc hj hf h0
    exact h1.trans h2.symm
  · have hpos : 0 < colorSum J f := lt_of_le_of_ne (colorSum_nonneg hf) (Ne.symm h0)
    by_cases h0' : colorSum (J.erase c) f = 0
    · obtain ⟨h1, h2⟩ :=
        one_sub_seqGrantProb_mul_seqNextRate_of_erase_sum_zero hc hj hf hpos h0'
      exact h1.trans h2.symm
    · have hf' : ∀ l ∈ J.erase c, 0 ≤ f l := fun l hl => hf l (Finset.mem_of_mem_erase hl)
      have hpos' : 0 < colorSum (J.erase c) f := lt_of_le_of_ne (colorSum_nonneg hf') (Ne.symm h0')
      rw [one_sub_seqGrantProb_mul_seqNextRate_of_erase_sum_pos j hc hf hpos']
      unfold seqTargetRate
      simp [h0]

end SequentialColorRates

/-! ### Subspace Dimension Bound and Maximal-Determinant Cramer Basis (Section B.1, lines 1416–1423) -/

section CramerBasis

/-- Helper: the span of a `Finset` in a finite-dimensional real vector space has `finrank` at most
the cardinality of the `Finset`. -/
private lemma finrank_span_finset_card_le
    {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (S : Finset V) :
    Module.finrank ℝ (Submodule.span ℝ (S : Set V)) ≤ S.card := by
  classical
  let T : (S → ℝ) →ₗ[ℝ] V :=
    { toFun := fun c => ∑ x : S, c x • x.1
      map_add' := fun c₁ c₂ => by
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp [Finset.smul_sum, mul_smul] }
  have hsub : Submodule.span ℝ (S : Set V) ≤ LinearMap.range T := by
    rw [Submodule.span_le]
    intro v hv
    refine ⟨Pi.single ⟨v, hv⟩ (1 : ℝ), ?_⟩
    simp [T, Pi.single_apply]
  calc
    Module.finrank ℝ (Submodule.span ℝ (S : Set V))
      ≤ Module.finrank ℝ (LinearMap.range T) := Submodule.finrank_mono hsub
    _ ≤ Module.finrank ℝ (S → ℝ) := LinearMap.finrank_range_le T
    _ = S.card := by simp

/-- Dividing step rates `f_j : Row → ℝ` on finite interval set `Row` by a common denominator `F`
(taking a common constant `c₀` on `{r | F r = 0}`) and adjoining the constant function `1` yields
a family spanning dimension at most `d₀ + h + 2`, where non-exceptional rates lie in a subspace `W`
of dimension `≤ d₀` and at most `h` exceptional colors remain in `J'`
(Section B.1, lines 1420–1422). -/
theorem finrank_span_scaled_rates_le
    {Color Row : Type*} [Fintype Row] [DecidableEq Color]
    (J' Exc : Finset Color) (f : Color → Row → ℝ) (F : Row → ℝ) (c₀ : ℝ)
    (W : Submodule ℝ (Row → ℝ)) (d₀ h : ℕ)
    (hd₀ : Module.finrank ℝ W ≤ d₀)
    (hh : (J' ∩ Exc).card ≤ h)
    (hW : ∀ j ∈ J', j ∉ Exc → f j ∈ W) :
    let φ : Color → Row → ℝ := fun j r => if F r = 0 then c₀ else f j r / F r
    Module.finrank ℝ
      (Submodule.span ℝ (insert (fun _ : Row => (1 : ℝ)) (φ '' (↑J' : Set Color)))) ≤
      d₀ + h + 2 := by
  classical
  intro φ
  let scalePos : (Row → ℝ) →ₗ[ℝ] (Row → ℝ) :=
    { toFun := fun u r => if F r = 0 then 0 else u r / F r
      map_add' := fun u v => by
        ext r; by_cases hF : F r = 0 <;> simp [hF, add_div]
      map_smul' := fun a u => by
        ext r; by_cases hF : F r = 0 <;> simp [hF, mul_div_assoc] }
  let constOne : Row → ℝ := fun _ => 1
  let indZero : Row → ℝ := fun r => if F r = 0 then 1 else 0
  let bW := Module.finBasis ℝ W
  let G_base : Finset (Row → ℝ) := {constOne, indZero}
  let G_W : Finset (Row → ℝ) := Finset.univ.image (fun i => scalePos (bW i).1)
  let G_exc : Finset (Row → ℝ) := (J' ∩ Exc).image (fun j => scalePos (f j))
  let G_all : Finset (Row → ℝ) := (G_base ∪ G_W) ∪ G_exc
  have hsub : Submodule.span ℝ (insert constOne (φ '' (↑J' : Set Color))) ≤
      Submodule.span ℝ (G_all : Set (Row → ℝ)) := by
    rw [Submodule.span_le]
    rintro g (rfl | ⟨j, hjJ, rfl⟩)
    · refine Submodule.subset_span ?_
      simp [G_all, G_base]
    · have hdecomp : φ j = c₀ • indZero + scalePos (f j) := by
        ext r
        by_cases hF : F r = 0 <;> simp [φ, indZero, scalePos, hF]
      rw [hdecomp]
      have hind : c₀ • indZero ∈ Submodule.span ℝ (G_all : Set (Row → ℝ)) :=
        Submodule.smul_mem _ _ (Submodule.subset_span (by simp [G_all, G_base]))
      refine add_mem hind ?_
      by_cases hjE : j ∈ Exc
      · refine Submodule.subset_span ?_
        have hmem : scalePos (f j) ∈ G_exc :=
          Finset.mem_image.mpr ⟨j, Finset.mem_inter.mpr ⟨hjJ, hjE⟩, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_union_right _ hmem)
      · let w : W := ⟨f j, hW j hjJ hjE⟩
        have hw : (w : Row → ℝ) = ∑ i, (bW.repr w i) • (bW i).1 := by
          have h1 : (∑ i, (bW.repr w i) • bW i) = w := bW.sum_repr w
          have h2 := congrArg (W.subtype) h1.symm
          rw [map_sum] at h2
          simpa using h2
        have hsw : scalePos (f j) = ∑ i, (bW.repr w i) • scalePos (bW i).1 := by
          change scalePos (w : Row → ℝ) = _
          rw [hw, map_sum]
          simp [map_smul]
        rw [hsw]
        refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        have hmem : scalePos (bW i).1 ∈ G_W := Finset.mem_image_of_mem _ (Finset.mem_univ i)
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))
  have hcard : G_all.card ≤ d₀ + h + 2 := by
    have hc1 : G_base.card ≤ 2 := Finset.card_le_two
    have hc2 : G_W.card ≤ d₀ := by
      calc
        G_W.card ≤ (Finset.univ : Finset (Fin (Module.finrank ℝ W))).card := Finset.card_image_le
        _ = Module.finrank ℝ W := by simp
        _ ≤ d₀ := hd₀
    have hc3 : G_exc.card ≤ h := Finset.card_image_le.trans hh
    calc
      G_all.card ≤ (G_base ∪ G_W).card + G_exc.card := Finset.card_union_le _ _
      _ ≤ (G_base.card + G_W.card) + G_exc.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (2 + d₀) + h := by omega
      _ = d₀ + h + 2 := by omega
  exact (Submodule.finrank_mono hsub).trans ((finrank_span_finset_card_le G_all).trans hcard)

/-- Specialization of `finrank_span_scaled_rates_le` directly to `seqNextRate J c`:
`{1} ∪ {φ_j | j ∈ J \ {c}}` spans dimension `≤ d₀ + h + 2` (and `≤ d₀ + 2` once `h = 0`,
i.e., after all exceptional colors have been granted; Section B.1, lines 1421–1422). -/
theorem finrank_span_seqNextRate_le
    {Color Row : Type*} [Fintype Row] [DecidableEq Color]
    (J Exc : Finset Color) (c : Color) (f : Color → Row → ℝ)
    (W : Submodule ℝ (Row → ℝ)) (d₀ h : ℕ)
    (hd₀ : Module.finrank ℝ W ≤ d₀)
    (hh : ((J.erase c) ∩ Exc).card ≤ h)
    (hW : ∀ j ∈ J.erase c, j ∉ Exc → f j ∈ W) :
    let φ : Color → Row → ℝ := fun j r => seqNextRate J c (fun l => f l r) j
    Module.finrank ℝ
      (Submodule.span ℝ (insert (fun _ : Row => (1 : ℝ)) (φ '' (↑(J.erase c) : Set Color)))) ≤
      d₀ + h + 2 :=
  finrank_span_scaled_rates_le (J.erase c) Exc f
    (fun r => colorSum (J.erase c) (fun l => f l r))
    (1 / (((J.erase c).card : ℝ))) W d₀ h hd₀ hh hW

theorem finrank_span_seqNextRate_no_exc_le
    {Color Row : Type*} [Fintype Row] [DecidableEq Color]
    (J : Finset Color) (c : Color) (f : Color → Row → ℝ)
    (W : Submodule ℝ (Row → ℝ)) (d₀ : ℕ)
    (hd₀ : Module.finrank ℝ W ≤ d₀)
    (hW : ∀ j ∈ J.erase c, f j ∈ W) :
    let φ : Color → Row → ℝ := fun j r => seqNextRate J c (fun l => f l r) j
    Module.finrank ℝ
      (Submodule.span ℝ (insert (fun _ : Row => (1 : ℝ)) (φ '' (↑(J.erase c) : Set Color)))) ≤
      d₀ + 2 := by
  simpa using finrank_span_seqNextRate_le J ∅ c f W d₀ 0 hd₀ (by simp) (by simpa using hW)

/-- Column space of a matrix `A : Row → Col → ℝ`, viewed as a submodule of `Row → ℝ`. -/
def matrixColSpace {Row Col : Type*} (A : Row → Col → ℝ) : Submodule ℝ (Row → ℝ) :=
  Submodule.span ℝ (Set.range (fun j : Col => fun i : Row => A i j))

/-- Helper: if `r` vectors `v : Fin r → (Row → ℝ)` are linearly independent over `ℝ`, then the
rows `i ↦ (b ↦ v b i)` span all of `Fin r → ℝ`. -/
private lemma span_transpose_eq_top_of_linearIndependent
    {Row : Type*} [Fintype Row] {r : ℕ} {v : Fin r → Row → ℝ}
    (hli : LinearIndependent ℝ v) :
    Submodule.span ℝ (Set.range (fun i : Row => fun b : Fin r => v b i)) = ⊤ := by
  classical
  let S := Submodule.span ℝ (Set.range (fun i : Row => fun b : Fin r => v b i))
  by_contra hne
  have hlt : S < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨φ, hφ0, hφS⟩ := Submodule.exists_le_ker_of_lt_top S hlt
  let c : Fin r → ℝ := fun b => φ (Pi.single b 1)
  have hc_comb : ∑ b : Fin r, c b • v b = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    let w : Fin r → ℝ := fun b => v b i
    have hw_mem : w ∈ S := Submodule.subset_span ⟨i, rfl⟩
    have hφw : φ w = 0 := hφS hw_mem
    have hw_eq : w = ∑ b : Fin r, w b • Pi.single b (1 : ℝ) := by
      ext b'; simp [w, Finset.sum_apply, Pi.single_apply]
    rw [hw_eq, map_sum] at hφw
    simpa [c, map_smul, smul_eq_mul, mul_comm] using hφw
  have hc0 : c = 0 := funext (Fintype.linearIndependent_iff.mp hli c hc_comb)
  apply hφ0
  ext b
  simpa using congrFun hc0 b

/-- Helper: a square real matrix `M : Matrix (Fin r) (Fin r) ℝ` whose rows are linearly independent
has `M.det ≠ 0`. -/
private lemma det_ne_zero_of_row_linearIndependent
    {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ}
    (hli : LinearIndependent ℝ (fun a : Fin r => fun b : Fin r => M a b)) :
    M.det ≠ 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp
  · have : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
    let bM : Module.Basis (Fin r) ℝ (Fin r → ℝ) :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    let L : Matrix (Fin r) (Fin r) ℝ := fun b₁ a => bM.repr (Pi.single b₁ 1) a
    have hLM : L * M = 1 := by
      ext b₁ b₂
      have hrepr : (∑ a : Fin r, (bM.repr (Pi.single b₁ 1) a) • M a) = Pi.single b₁ (1 : ℝ) := by
        simpa [bM] using bM.sum_repr (Pi.single b₁ (1 : ℝ))
      have hb₂ := congrFun hrepr b₂
      simp only [Matrix.mul_apply, Matrix.one_apply]
      simpa [L, Pi.single_apply, eq_comm] using hb₂
    have hdet : L.det * M.det = 1 := by
      rw [← Matrix.det_mul, hLM, Matrix.det_one]
    intro h0
    rw [h0, mul_zero] at hdet
    exact zero_ne_one hdet

/-- Existence of a nonsingular `r × r` submatrix where `r = finrank (matrixColSpace A)`. -/
lemma exists_nonsingular_submatrix
    {Row Col : Type*} [Fintype Row] [Fintype Col]
    (A : Row → Col → ℝ) :
    let r := Module.finrank ℝ (matrixColSpace A)
    ∃ (eI : Fin r → Row) (eK : Fin r → Col),
      Matrix.det (fun a b : Fin r => A (eI a) (eK b)) ≠ 0 := by
  classical
  intro r
  let colSet : Set (Row → ℝ) := Set.range (fun j : Col => fun i : Row => A i j)
  obtain ⟨B_cols, hB_sub, hB_span_eq, hB_li⟩ :=
    exists_linearIndependent ℝ colSet
  have hB_fin : B_cols.Finite := (Set.finite_range _).subset hB_sub
  let _instB : Fintype B_cols := hB_fin.fintype
  let bCol : Module.Basis B_cols ℝ (Submodule.span ℝ (Set.range (Subtype.val : B_cols → Row → ℝ))) :=
    Module.Basis.span hB_li
  have hcardK : Fintype.card B_cols = r := by
    have h1 := Module.finrank_eq_card_basis bCol
    rw [Subtype.range_coe, hB_span_eq] at h1
    exact h1.symm
  let equivK : Fin r ≃ B_cols := (Fintype.equivFinOfCardEq hcardK).symm
  have heK_ex : ∀ b : Fin r, ∃ j : Col, (fun i : Row => A i j) = (equivK b).1 :=
    fun b => hB_sub (equivK b).2
  let eK : Fin r → Col := fun b => Classical.choose (heK_ex b)
  have heK_spec : ∀ b : Fin r, (fun i : Row => A i (eK b)) = (equivK b).1 :=
    fun b => Classical.choose_spec (heK_ex b)
  have hli_v : LinearIndependent ℝ (fun b : Fin r => fun i : Row => A i (eK b)) := by
    have hcomp : (fun b : Fin r => fun i : Row => A i (eK b)) =
        ((↑) : B_cols → Row → ℝ) ∘ equivK := by
      ext b i; exact congrFun (heK_spec b) i
    rw [hcomp]
    exact hB_li.comp equivK equivK.injective
  have htop := span_transpose_eq_top_of_linearIndependent hli_v
  let rowSet : Set (Fin r → ℝ) := Set.range (fun i : Row => fun b : Fin r => A i (eK b))
  obtain ⟨B_rows, hR_sub, hR_span_eq, hR_li⟩ :=
    exists_linearIndependent ℝ rowSet
  have hR_top : Submodule.span ℝ (Set.range (Subtype.val : B_rows → Fin r → ℝ)) = ⊤ := by
    rw [Subtype.range_coe, hR_span_eq]
    exact htop
  have hR_fin : B_rows.Finite := (Set.finite_range _).subset hR_sub
  let _instR : Fintype B_rows := hR_fin.fintype
  let bRow : Module.Basis B_rows ℝ (Fin r → ℝ) :=
    Module.Basis.mk hR_li (by rw [hR_top])
  have hcardI : Fintype.card B_rows = r := by
    have h1 := Module.finrank_eq_card_basis bRow
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let equivI : Fin r ≃ B_rows := (Fintype.equivFinOfCardEq hcardI).symm
  have heI_ex : ∀ a : Fin r, ∃ i : Row, (fun b : Fin r => A i (eK b)) = (equivI a).1 :=
    fun a => hR_sub (equivI a).2
  let eI : Fin r → Row := fun a => Classical.choose (heI_ex a)
  have heI_spec : ∀ a : Fin r, (fun b : Fin r => A (eI a) (eK b)) = (equivI a).1 :=
    fun a => Classical.choose_spec (heI_ex a)
  have hli_rows : LinearIndependent ℝ (fun a : Fin r => fun b : Fin r => A (eI a) (eK b)) := by
    have hcomp : (fun a : Fin r => fun b : Fin r => A (eI a) (eK b)) =
        ((↑) : B_rows → Fin r → ℝ) ∘ equivI := by
      ext a b; exact congrFun (heI_spec a) b
    rw [hcomp]
    exact hR_li.comp equivI equivI.injective
  exact ⟨eI, eK, det_ne_zero_of_row_linearIndependent hli_rows⟩

/-- **Maximal-determinant Cramer basis theorem** (Section B.1, lines 1416–1420):
For any finite matrix `A : Row → Col → ℝ` whose columns span a subspace of dimension `r`,
choosing injective `r`-tuples of rows `eI : Fin r ↪ Row` and columns `eK : Fin r ↪ Col`
maximizing `|det A_{eI, eK}| > 0` expresses **every** column `j : Col` of `A` as a linear
combination of the `r` columns `eK b` (`b : Fin r`) with every coefficient having absolute value
`≤ 1`. -/
theorem exists_cramer_bounded_basis
    {Row Col : Type*} [Fintype Row] [Fintype Col]
    (A : Row → Col → ℝ) :
    let r := Module.finrank ℝ (matrixColSpace A)
    ∃ (eI : Fin r ↪ Row) (eK : Fin r ↪ Col) (coeff : Col → Fin r → ℝ),
      0 < |Matrix.det (fun a b : Fin r => A (eI a) (eK b))| ∧
      (∀ (eI' : Fin r → Row) (eK' : Fin r → Col),
        |Matrix.det (fun a b : Fin r => A (eI' a) (eK' b))| ≤
          |Matrix.det (fun a b : Fin r => A (eI a) (eK b))|) ∧
      (∀ (j : Col) (b : Fin r), |coeff j b| ≤ 1) ∧
      (∀ (j : Col) (i : Row), A i j = ∑ b : Fin r, coeff j b * A i (eK b)) := by
  classical
  intro r
  obtain ⟨eI₀, eK₀, hdet₀⟩ := exists_nonsingular_submatrix A
  let score : (Fin r → Row) × (Fin r → Col) → ℝ :=
    fun p => |Matrix.det (fun a b : Fin r => A (p.1 a) (p.2 b))|
  obtain ⟨⟨eI, eK⟩, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ score ⟨(eI₀, eK₀), Finset.mem_univ _⟩
  let M : Matrix (Fin r) (Fin r) ℝ := fun a b => A (eI a) (eK b)
  have hdet_pos : 0 < |M.det| :=
    lt_of_lt_of_le (abs_pos.mpr hdet₀) (hmax (eI₀, eK₀) (Finset.mem_univ _))
  have hdet_ne : M.det ≠ 0 := abs_pos.mp hdet_pos
  have hinjI : Function.Injective eI := by
    intro a₁ a₂ hEq
    by_contra hne
    have hz : M.det = 0 := Matrix.det_zero_of_row_eq hne (by ext b; simp [M, hEq])
    exact hdet_ne hz
  have hinjK : Function.Injective eK := by
    intro b₁ b₂ hEq
    by_contra hne
    have hz : M.det = 0 := Matrix.det_zero_of_column_eq hne (fun a => by simp [M, hEq])
    exact hdet_ne hz
  let coeff : Col → Fin r → ℝ :=
    fun j b => (M.cramer (fun a => A (eI a) j) b) / M.det
  have hcoeff_le : ∀ (j : Col) (b : Fin r), |coeff j b| ≤ 1 := by
    intro j b
    let eK' : Fin r → Col := Function.update eK b j
    have hupd : (fun a b' : Fin r => A (eI a) (eK' b')) =
        M.updateCol b (fun a => A (eI a) j) := by
      ext a b'
      by_cases hb : b' = b
      · subst hb; simp [eK', M, Matrix.updateCol]
      · simp [eK', M, Matrix.updateCol, hb]
    have hle : |M.cramer (fun a => A (eI a) j) b| ≤ |M.det| := by
      rw [Matrix.cramer_apply, ← hupd]
      exact hmax (eI, eK') (Finset.mem_univ _)
    dsimp [coeff]
    rw [abs_div]
    exact (div_le_one hdet_pos).mpr hle
  have hmul_zero : ∀ c : Fin r → ℝ, M.mulVec c = 0 → c = 0 := by
    intro c hc
    have h1 := congrArg M.adjugate.mulVec hc
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact (smul_eq_zero.mp h1).resolve_left hdet_ne
  have hcomb : ∀ (j : Col) (i : Row), A i j = ∑ b : Fin r, coeff j b * A i (eK b) := by
    by_cases hr0 : r = 0
    · intro j i
      have hbot : matrixColSpace A = ⊥ := Submodule.finrank_eq_zero.mp hr0
      have hmem : (fun i' : Row => A i' j) ∈ matrixColSpace A :=
        Submodule.subset_span ⟨j, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have hA0 : A i j = 0 := congrFun hmem i
      have hsum0 : (∑ b : Fin r, coeff j b * A i (eK b)) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        exact False.elim (by have := b.isLt; omega)
      rw [hA0, hsum0]
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
      let u : Fin r → matrixColSpace A :=
        fun b => ⟨fun i => A i (eK b), Submodule.subset_span ⟨eK b, rfl⟩⟩
      let res : matrixColSpace A →ₗ[ℝ] (Fin r → ℝ) :=
        { toFun := fun w a => w.1 (eI a)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hli_u : LinearIndependent ℝ u := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hres : res (∑ b : Fin r, c b • u b) = 0 := by rw [hc, map_zero]
        have hmv : M.mulVec c = 0 := by
          ext a
          have ha := congrFun hres a
          simpa [res, u, M, Matrix.mulVec, dotProduct, mul_comm] using ha
        exact fun b => congrFun (hmul_zero c hmv) b
      let bCol : Module.Basis (Fin r) ℝ (matrixColSpace A) :=
        basisOfLinearIndependentOfCardEqFinrank hli_u (by simp [r])
      intro j i
      let col_j : matrixColSpace A := ⟨fun i' => A i' j, Submodule.subset_span ⟨j, rfl⟩⟩
      let approx_j : matrixColSpace A := ∑ b : Fin r, coeff j b • u b
      have hres_eq : res approx_j = res col_j := by
        have hcram := Matrix.mulVec_cramer M (fun a => A (eI a) j)
        ext a
        have ha := congrFun hcram a
        dsimp [Matrix.mulVec, dotProduct] at ha
        have hdiv : (∑ b : Fin r, M a b * M.cramer (fun a' => A (eI a') j) b) / M.det =
            A (eI a) j := by
          rw [ha, mul_div_cancel_left₀ _ hdet_ne]
        rw [Finset.sum_div] at hdiv
        simpa [res, approx_j, col_j, u, coeff, M, mul_div_assoc, mul_comm] using hdiv
      let diff : matrixColSpace A := approx_j - col_j
      have hdiff_repr : diff = ∑ b : Fin r, (bCol.repr diff b) • u b := by
        simpa [bCol] using (bCol.sum_repr diff).symm
      have hres_diff : res diff = 0 := by
        simp [diff, hres_eq]
      rw [hdiff_repr] at hres_diff
      have hmv : M.mulVec (bCol.repr diff) = 0 := by
        ext a
        have ha := congrFun hres_diff a
        simpa [res, u, M, Matrix.mulVec, dotProduct, mul_comm] using ha
      have hrepr0 : (bCol.repr diff : Fin r → ℝ) = 0 := hmul_zero _ hmv
      have hdiff0 : diff = 0 := by
        rw [hdiff_repr]
        simp [show ∀ b, bCol.repr diff b = 0 from fun b => congrFun hrepr0 b]
      have hEq : col_j = approx_j := (sub_eq_zero.mp hdiff0).symm
      have hval : (matrixColSpace A).subtype col_j =
          (matrixColSpace A).subtype (∑ b : Fin r, coeff j b • u b) :=
        congrArg (matrixColSpace A).subtype hEq
      rw [map_sum] at hval
      have hi := congrFun hval i
      simpa [col_j, u] using hi
  exact ⟨⟨eI, hinjI⟩, ⟨eK, hinjK⟩, coeff, hdet_pos,
    fun eI' eK' => hmax (eI', eK') (Finset.mem_univ _), hcoeff_le, hcomb⟩

/-- Finset-indexed formulation of `exists_cramer_bounded_basis`: when `finrank (matrixColSpace A) ≤ B`,
there exist row subset `I` and column subset `K` with `I.card = K.card = finrank ≤ B` such that
every column of `A` is a `[-1, 1]`-linear combination of the columns in `K`. -/
theorem exists_cramer_bounded_finset_basis
    {Row Col : Type*} [Fintype Row] [DecidableEq Row] [Fintype Col] [DecidableEq Col]
    (A : Row → Col → ℝ) {B : ℕ}
    (hB : Module.finrank ℝ (matrixColSpace A) ≤ B) :
    ∃ (I : Finset Row) (K : Finset Col) (c : Col → Col → ℝ),
      I.card = Module.finrank ℝ (matrixColSpace A) ∧
      K.card = Module.finrank ℝ (matrixColSpace A) ∧
      K.card ≤ B ∧
      (∀ j k, |c j k| ≤ 1) ∧
      (∀ (j : Col) (i : Row), A i j = ∑ k ∈ K, c j k * A i k) := by
  obtain ⟨eI, eK, coeff, _, _, hcoeff, hcomb⟩ := exists_cramer_bounded_basis A
  let I : Finset Row := Finset.univ.map eI
  let K : Finset Col := Finset.univ.map eK
  let c : Col → Col → ℝ := fun j k =>
    if hk : ∃ b, eK b = k then coeff j (Classical.choose hk) else 0
  refine ⟨I, K, c, by simp [I], by simp [K], by simpa [K] using hB, ?_, ?_⟩
  · intro j k
    dsimp [c]
    split_ifs with hk
    · exact hcoeff j _
    · simp
  · intro j i
    rw [hcomb j i]
    dsimp [K]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hk : ∃ b', eK b' = eK b := ⟨b, rfl⟩
    have hchoose : Classical.choose hk = b := eK.injective (Classical.choose_spec hk)
    dsimp [c]
    simp only [hk, ↓reduceDIte, hchoose]

end CramerBasis

/-! ### Error Propagation Across `m` Sequential Color Grants (Section B.1, lines 1424–1428) -/

section SequentialErrorPropagation

private lemma integrableOn_finset_sum'
    {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (C : Set α)
    (s : Finset ι) (g : ι → α → ℝ)
    (hg : ∀ i ∈ s, IntegrableOn (g i) C μ) :
    IntegrableOn (fun x => ∑ i ∈ s, g i x) C μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : IntegrableOn (g a) C μ := hg a (Finset.mem_insert_self a s)
    have hs_int : IntegrableOn (fun x => ∑ i ∈ s, g i x) C μ :=
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hadd : IntegrableOn (fun x => g a x + ∑ i ∈ s, g i x) C μ := ha_int.add hs_int
    have hEq : (fun x => ∑ i ∈ insert a s, g i x) = (fun x => g a x + ∑ i ∈ s, g i x) := by
      ext x; exact Finset.sum_insert ha
    rwa [hEq]

private lemma setIntegral_finset_sum
    {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (C : Set α)
    (s : Finset ι) (g : ι → α → ℝ)
    (hg : ∀ i ∈ s, IntegrableOn (g i) C μ) :
    (∫ x in C, (∑ i ∈ s, g i x) ∂μ) = ∑ i ∈ s, ∫ x in C, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : IntegrableOn (g a) C μ := hg a (Finset.mem_insert_self a s)
    have hs_int : IntegrableOn (fun x => ∑ i ∈ s, g i x) C μ :=
      integrableOn_finset_sum' μ C s g (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hEq : (∫ x in C, (∑ i ∈ insert a s, g i x) ∂μ) =
        ∫ x in C, (g a x + ∑ i ∈ s, g i x) ∂μ := by
      refine congrArg (fun fn : α → ℝ => ∫ x in C, fn x ∂μ) ?_
      ext x; exact Finset.sum_insert ha
    rw [hEq, integral_add ha_int hs_int, Finset.sum_insert ha,
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))]

/-- If every basis function `g_b` (`b : Fin r`, `r ≤ B`) has test error
`|∫_C g_b (1_Y - p) dμ| ≤ e`, then every function `ψ` expressible on `C` as a `[-1, 1]`-linear
combination of the basis functions has test error `≤ B * e` (Section B.1, lines 1425–1426). -/
theorem basis_comb_test_error_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {C : Set α} (hC : MeasurableSet C)
    {r B : ℕ} (hrB : r ≤ B)
    (basis : Fin r → α → ℝ) (Δ : α → ℝ)
    (hint : ∀ b : Fin r, IntegrableOn (fun x => basis b x * Δ x) C μ)
    {e : ℝ} (he : 0 ≤ e)
    (herr : ∀ b : Fin r, |∫ x in C, basis b x * Δ x ∂μ| ≤ e)
    {ψ : α → ℝ} {coeff : Fin r → ℝ}
    (hcoeff : ∀ b : Fin r, |coeff b| ≤ 1)
    (hψ : ∀ x ∈ C, ψ x = ∑ b : Fin r, coeff b * basis b x) :
    |∫ x in C, ψ x * Δ x ∂μ| ≤ (B : ℝ) * e := by
  have hcongr : ∫ x in C, ψ x * Δ x ∂μ =
      ∫ x in C, (∑ b : Fin r, coeff b * (basis b x * Δ x)) ∂μ := by
    refine setIntegral_congr_fun hC fun x hx => ?_
    rw [hψ x hx, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
  rw [hcongr, setIntegral_finset_sum μ C Finset.univ _ (fun b _ => (hint b).const_mul (coeff b))]
  calc
    |∑ b : Fin r, ∫ x in C, coeff b * (basis b x * Δ x) ∂μ|
      ≤ ∑ b : Fin r, |∫ x in C, coeff b * (basis b x * Δ x) ∂μ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b : Fin r, |coeff b| * |∫ x in C, basis b x * Δ x ∂μ| := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [integral_const_mul, abs_mul]
    _ ≤ ∑ _b : Fin r, 1 * e := by
        refine Finset.sum_le_sum fun b _ => ?_
        exact mul_le_mul (hcoeff b) (herr b) (abs_nonneg _) zero_le_one
    _ = (r : ℝ) * e := by simp
    _ ≤ (B : ℝ) * e := mul_le_mul_of_nonneg_right (by exact_mod_cast hrB) he

/-- Helper: measurable functions bounded in `[0, 1]` on a measurable set `C` are integrable on `C`
under any finite measure `μ`. -/
private lemma integrableOn_of_mem_Icc_zero_one
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {C : Set α} (hC : MeasurableSet C) {g : α → ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ x ∈ C, g x ∈ Set.Icc (0 : ℝ) 1) :
    IntegrableOn g C μ := by
  refine Integrable.mono' (integrableOn_const (hs := measure_ne_top μ C) (C := (1 : ℝ)))
    hg_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hC] with x hx
  rcases hg_bdd x hx with ⟨h0, h1⟩
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1

lemma measurable_seqTargetRate_of_mem
    {Color α : Type*} [MeasurableSpace α]
    {J : Finset Color} {f : Color → α → ℝ} {j : Color}
    (hj : j ∈ J) (hf : ∀ l ∈ J, Measurable (f l)) :
    Measurable (fun x => seqTargetRate J (fun l => f l x) j) := by
  have hsum : Measurable (fun x => colorSum J (fun l => f l x)) :=
    Finset.measurable_sum J fun l hl => hf l hl
  have hset : MeasurableSet {x : α | colorSum J (fun l => f l x) = 0} :=
    hsum (measurableSet_singleton 0)
  exact Measurable.ite hset measurable_const ((hf j hj).div hsum)

/-- Single-step sequential grant update identities (Section B.1, lines 1424–1426):
for a physical grant `Y ⊆ C` to `c ∈ J`:
1. The granted mass `μ.real Y` differs from `∫_C p dμ` by `∫_C 1 · (1_Y - p) dμ`.
2. For each remaining waiting color `j ∈ J \ {c}`, the updated target `∫_{C \ Y} φ_j dμ` differs
   from the old target `∫_C (seqTargetRate J f j) dμ` by `- ∫_C φ_j (1_Y - p) dμ`. -/
theorem single_grant_target_update
    {Color α : Type*} [DecidableEq Color] [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    {C Y : Set α} (hC : MeasurableSet C) (hY : MeasurableSet Y) (hYC : Y ⊆ C)
    {J : Finset Color} {c : Color} (hc : c ∈ J)
    (f : Color → α → ℝ)
    (hf_meas : ∀ l ∈ J, Measurable (f l))
    (hf_nn : ∀ l ∈ J, ∀ x ∈ C, 0 ≤ f l x) :
    let indY : α → ℝ := Y.indicator (fun _ => (1 : ℝ))
    let p : α → ℝ := fun x => seqGrantProb J c (fun l => f l x)
    let φ : Color → α → ℝ := fun j x => seqNextRate J c (fun l => f l x) j
    (μ.real Y - (∫ x in C, seqTargetRate J (fun l => f l x) c ∂μ) =
      ∫ x in C, (1 : ℝ) * (indY x - p x) ∂μ) ∧
    (∀ j ∈ J.erase c,
      (∫ x in C \ Y, seqTargetRate (J.erase c) (fun l => f l x) j ∂μ) -
        (∫ x in C, seqTargetRate J (fun l => f l x) j ∂μ) =
      - ∫ x in C, φ j x * (indY x - p x) ∂μ) := by
  intro indY p φ
  have hindY_meas : Measurable indY := measurable_const.indicator hY
  have hindY_int : IntegrableOn indY C μ :=
    integrableOn_of_mem_Icc_zero_one μ hC hindY_meas fun x _ => by
      by_cases hx : x ∈ Y <;> simp [indY, hx]
  have hp_meas : Measurable p := measurable_seqTargetRate_of_mem hc hf_meas
  have hp_int : IntegrableOn p C μ :=
    integrableOn_of_mem_Icc_zero_one μ hC hp_meas fun x hx =>
      seqGrantProb_mem_Icc hc (fun l hl => hf_nn l hl x hx)
  constructor
  · have h_ind_int : ∫ x in C, indY x ∂μ = μ.real Y := by
      dsimp [indY]
      rw [setIntegral_indicator hY, inter_eq_self_of_subset_right hYC]
      simp [Measure.real]
    simp only [one_mul]
    rw [integral_sub hindY_int hp_int, h_ind_int]
    rfl
  · intro j hj
    have hφ_meas : Measurable (φ j) :=
      measurable_seqTargetRate_of_mem hj (fun l hl => hf_meas l (Finset.mem_of_mem_erase hl))
    have hφ_bdd : ∀ x ∈ C, φ j x ∈ Set.Icc (0 : ℝ) 1 :=
      fun x hx => seqNextRate_mem_Icc hj (fun l hl => hf_nn l hl x hx)
    have h_new : ∫ x in C \ Y, seqTargetRate (J.erase c) (fun l => f l x) j ∂μ =
        ∫ x in C, (1 - indY x) * φ j x ∂μ := by
      have hEq : ∫ x in C, (1 - indY x) * φ j x ∂μ =
          ∫ x in C, Yᶜ.indicator (φ j) x ∂μ := by
        refine setIntegral_congr_fun hC fun x _ => ?_
        by_cases hx : x ∈ Y <;> simp [indY, hx]
      rw [hEq, setIntegral_indicator hY.compl]
      rfl
    have h_old : ∫ x in C, seqTargetRate J (fun l => f l x) j ∂μ =
        ∫ x in C, (1 - p x) * φ j x ∂μ := by
      refine setIntegral_congr_fun hC fun x hx => ?_
      exact (one_sub_seqGrantProb_mul_seqNextRate hc hj (fun l hl => hf_nn l hl x hx)).symm
    have hint1 : IntegrableOn (fun x => (1 - indY x) * φ j x) C μ :=
      integrableOn_of_mem_Icc_zero_one μ hC ((measurable_const.sub hindY_meas).mul hφ_meas)
        fun x hx => by
          rcases hφ_bdd x hx with ⟨h0, h1⟩
          by_cases hxy : x ∈ Y <;> simp [indY, hxy, h0, h1]
    have hint2 : IntegrableOn (fun x => (1 - p x) * φ j x) C μ :=
      integrableOn_of_mem_Icc_zero_one μ hC ((measurable_const.sub hp_meas).mul hφ_meas)
        fun x hx => by
          rcases hφ_bdd x hx with ⟨h0, h1⟩
          rcases seqGrantProb_mem_Icc hc (fun l hl => hf_nn l hl x hx) with ⟨hp0, hp1⟩
          exact ⟨mul_nonneg (by linarith) h0, by nlinarith⟩
    rw [h_new, h_old, ← integral_sub hint1 hint2, ← integral_neg]
    refine setIntegral_congr_fun hC fun x _ => ?_
    ring

/-- **Sequential error propagation across `m` color grants** (Section B.1, lines 1424–1428):
Given `m ≥ 1` distinct colors `colors : Fin m ↪ Color` forming `J₀ = Finset.univ.map colors`,
and sequential physical grants `Y : Fin m → Set α` from initial cake `C₀` (with
`C (s + 1) = C s \ Y s` and the last color taking the remainder `Y (m - 1) = C (m - 1)`), if at
every step `s < m - 1` both the constant `1` and each waiting target `φ_j` have test error
`≤ B * e`, then:
1. The pieces `Y s` are pairwise disjoint and partition `C₀`.
2. Every granted color `s : Fin m` satisfies the sharp bound
   `|μ.real (Y s) - ∫_{C₀} seqTargetRate J₀ f (colors s) dμ| ≤ m * B * e`,
   and hence also `≤ 2 * m * B * e`. -/
theorem sequential_grants_error_le
    {Color α : Type*} [DecidableEq Color] [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    {m B : ℕ} (hm : 1 ≤ m)
    (colors : Fin m ↪ Color)
    (f : Color → α → ℝ)
    (hf_meas : ∀ s : Fin m, Measurable (f (colors s)))
    (C : Fin (m + 1) → Set α)
    (Y : Fin m → Set α)
    (hC₀ : MeasurableSet (C 0))
    (hf_nn : ∀ s : Fin m, ∀ x ∈ C 0, 0 ≤ f (colors s) x)
    (hY_meas : ∀ s : Fin m, MeasurableSet (Y s))
    (hY_sub : ∀ s : Fin m, Y s ⊆ C s.castSucc)
    (hC_step : ∀ s : Fin m, C s.succ = C s.castSucc \ Y s)
    (hY_last : Y ⟨m - 1, by omega⟩ = C ⟨m - 1, by omega⟩)
    {e : ℝ} (he : 0 ≤ e)
    (hstep_err : ∀ (s : Fin m), s.val + 1 < m →
      let Js : Finset Color := (Finset.univ.filter (fun t : Fin m => s ≤ t)).map colors
      let indYs : α → ℝ := (Y s).indicator (fun _ => (1 : ℝ))
      let ps : α → ℝ := fun x => seqGrantProb Js (colors s) (fun l => f l x)
      (|∫ x in C s.castSucc, (1 : ℝ) * (indYs x - ps x) ∂μ| ≤ (B : ℝ) * e) ∧
      (∀ t : Fin m, s < t →
        |∫ x in C s.castSucc,
          seqNextRate Js (colors s) (fun l => f l x) (colors t) * (indYs x - ps x) ∂μ| ≤
          (B : ℝ) * e)) :
    let J₀ : Finset Color := Finset.univ.map colors
    Pairwise (fun s t : Fin m => Disjoint (Y s) (Y t)) ∧
    (⋃ s : Fin m, Y s) = C 0 ∧
    ∀ s : Fin m,
      |μ.real (Y s) - ∫ x in C 0, seqTargetRate J₀ (fun l => f l x) (colors s) ∂μ| ≤
        (m : ℝ) * (B : ℝ) * e ∧
      |μ.real (Y s) - ∫ x in C 0, seqTargetRate J₀ (fun l => f l x) (colors s) ∂μ| ≤
        2 * (m : ℝ) * (B : ℝ) * e := by
  intro J₀
  have hC_anti : ∀ k : Fin (m + 1), C k ⊆ C 0 := by
    intro k
    induction k using Fin.induction with
    | zero => exact Subset.rfl
    | succ s ih =>
      rw [hC_step s]
      exact sdiff_subset.trans ih
  have hC_meas : ∀ k : Fin (m + 1), MeasurableSet (C k) := by
    intro k
    induction k using Fin.induction with
    | zero => exact hC₀
    | succ s ih =>
      rw [hC_step s]
      exact ih.diff (hY_meas s)
  have hC_mono : ∀ {a b : Fin (m + 1)}, a ≤ b → C b ⊆ C a := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hab)
    induction d generalizing b with
    | zero =>
      have hEq : b = a := Fin.ext (by omega)
      subst hEq; exact Subset.rfl
    | succ d ih =>
      let b' : Fin m := ⟨a.val + d, by have := b.isLt; omega⟩
      have hb_eq : b = b'.succ := Fin.ext (by simp [b']; omega)
      rw [hb_eq, hC_step b']
      exact sdiff_subset.trans
        (ih (b := b'.castSucc) (Fin.le_iff_val_le_val.mpr (by simp [b'])) (by simp [b']))
  have hdisj : Pairwise (fun s t : Fin m => Disjoint (Y s) (Y t)) := by
    intro s t hst
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · rw [Set.disjoint_left]
      intro x hxs hxt
      have hsub : C t.castSucc ⊆ C s.succ :=
        hC_mono (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt)))
      have hxCs1 : x ∈ C s.succ := hsub (hY_sub t hxt)
      rw [hC_step s] at hxCs1
      exact hxCs1.2 hxs
    · rw [Set.disjoint_left]
      intro x hxs hxt
      have hsub : C s.castSucc ⊆ C t.succ :=
        hC_mono (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hgt)))
      have hxCt1 : x ∈ C t.succ := hsub (hY_sub s hxs)
      rw [hC_step t] at hxCt1
      exact hxCt1.2 hxt
  have hunion : (⋃ s : Fin m, Y s) = C 0 := by
    refine Subset.antisymm ?_ ?_
    · exact iUnion_subset fun s => (hY_sub s).trans (hC_anti s.castSucc)
    · intro x hx0
      have hlast_empty : C ⟨m, Nat.lt_succ_self m⟩ = ∅ := by
        let lastIdx : Fin m := ⟨m - 1, by omega⟩
        have hsucc : lastIdx.succ = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by simp [lastIdx]; omega)
        have hcast : lastIdx.castSucc = ⟨m - 1, by omega⟩ := Fin.ext rfl
        rw [← hsucc, hC_step lastIdx]
        have hYeq : Y lastIdx = C lastIdx.castSucc := by
          simpa [lastIdx, hcast] using hY_last
        simp [hYeq]
      by_contra hnot
      simp only [mem_iUnion, not_exists] at hnot
      have hall : ∀ k : Fin (m + 1), x ∈ C k := by
        intro k
        induction k using Fin.induction with
        | zero => exact hx0
        | succ s ih =>
          rw [hC_step s]
          exact ⟨ih, hnot s⟩
      have hxm := hall ⟨m, Nat.lt_succ_self m⟩
      rw [hlast_empty] at hxm
      exact hxm
  let Jset : Fin m → Finset Color :=
    fun r => (Finset.univ.filter (fun t : Fin m => r ≤ t)).map colors
  have hJ0_eq : Jset ⟨0, by omega⟩ = J₀ := by
    ext l
    simp only [Jset, J₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, _, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨a, Fin.le_iff_val_le_val.mpr (Nat.zero_le a.val), rfl⟩
  have hJerase : ∀ (r : Fin m) (hr : r.val + 1 < m),
      (Jset r).erase (colors r) = Jset ⟨r.val + 1, hr⟩ := by
    intro r hr
    ext l
    simp only [Jset, Finset.mem_erase, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hne, t, hrt, rfl⟩
      refine ⟨t, ?_, rfl⟩
      have hne_t : t ≠ r := fun h => hne (h ▸ rfl)
      exact Fin.le_iff_val_le_val.mpr
        (Nat.succ_le_of_lt (lt_of_le_of_ne (Fin.le_iff_val_le_val.mp hrt) (Fin.val_ne_of_ne hne_t.symm)))
    · rintro ⟨t, hrt, rfl⟩
      have hlt : r < t := Fin.lt_def.mpr (Fin.le_iff_val_le_val.mp hrt)
      exact ⟨fun h => hlt.ne' (colors.injective h), t, le_of_lt hlt, rfl⟩
  let targetAt : ∀ (r : Fin m), Color → ℝ :=
    fun r c => ∫ x in C r.castSucc, seqTargetRate (Jset r) (fun l => f l x) c ∂μ
  have hdrift : ∀ (s : Fin m) (d : ℕ) (hd : d ≤ s.val),
      |targetAt ⟨d, lt_of_le_of_lt hd s.isLt⟩ (colors s) - targetAt ⟨0, by omega⟩ (colors s)| ≤
        (d : ℝ) * ((B : ℝ) * e) := by
    intro s d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have hd_lt : d + 1 < m := lt_of_le_of_lt hd s.isLt
      let r : Fin m := ⟨d, Nat.lt_of_succ_lt hd_lt⟩
      have hr_lt : r.val + 1 < m := hd_lt
      have hrs : r < s := Fin.lt_def.mpr hd
      have hcr_mem : colors r ∈ Jset r := by
        simp [Jset]
      have hcs_mem : colors s ∈ (Jset r).erase (colors r) := by
        rw [hJerase r hr_lt]
        simp only [Jset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨s, Fin.le_iff_val_le_val.mpr hd, rfl⟩
      have hf_meas_r : ∀ l ∈ Jset r, Measurable (f l) := by
        intro l hl
        rcases Finset.mem_map.mp hl with ⟨t, _, rfl⟩
        exact hf_meas t
      have hf_nn_r : ∀ l ∈ Jset r, ∀ x ∈ C r.castSucc, 0 ≤ f l x := by
        intro l hl x hx
        rcases Finset.mem_map.mp hl with ⟨t, _, rfl⟩
        exact hf_nn t x (hC_anti r.castSucc hx)
      have hupd := (single_grant_target_update μ (hC_meas r.castSucc) (hY_meas r) (hY_sub r)
        hcr_mem f hf_meas_r hf_nn_r).2 (colors s) hcs_mem
      have hnext_eq : targetAt ⟨d + 1, hd_lt⟩ (colors s) =
          ∫ x in C r.castSucc \ Y r,
            seqTargetRate ((Jset r).erase (colors r)) (fun l => f l x) (colors s) ∂μ := by
        have hCr1 : C (⟨d + 1, hd_lt⟩ : Fin m).castSucc = C r.castSucc \ Y r := by
          have h1 : (⟨d + 1, hd_lt⟩ : Fin m).castSucc = r.succ := Fin.ext rfl
          rw [h1, hC_step r]
        change ∫ x in C (⟨d + 1, hd_lt⟩ : Fin m).castSucc,
            seqTargetRate (Jset ⟨d + 1, hd_lt⟩) (fun l => f l x) (colors s) ∂μ = _
        rw [hCr1, hJerase r hr_lt]
      have hstep : |targetAt ⟨d + 1, hd_lt⟩ (colors s) - targetAt r (colors s)| ≤ (B : ℝ) * e := by
        rw [hnext_eq]
        dsimp [targetAt]
        rw [hupd, abs_neg]
        exact (hstep_err r hr_lt).2 s hrs
      have hprev := ih (Nat.le_of_succ_le hd)
      calc
        |targetAt ⟨d + 1, hd_lt⟩ (colors s) - targetAt ⟨0, by omega⟩ (colors s)|
          = |(targetAt ⟨d + 1, hd_lt⟩ (colors s) - targetAt r (colors s)) +
              (targetAt r (colors s) - targetAt ⟨0, by omega⟩ (colors s))| := by ring_nf
        _ ≤ |targetAt ⟨d + 1, hd_lt⟩ (colors s) - targetAt r (colors s)| +
              |targetAt r (colors s) - targetAt ⟨0, by omega⟩ (colors s)| := abs_add_le _ _
        _ ≤ (B : ℝ) * e + (d : ℝ) * ((B : ℝ) * e) := add_le_add hstep hprev
        _ = ((d + 1 : ℕ) : ℝ) * ((B : ℝ) * e) := by push_cast; ring
  refine ⟨hdisj, hunion, fun s => ?_⟩
  have hBe_nn : 0 ≤ (B : ℝ) * e := by positivity
  have hmBe_nn : 0 ≤ (m : ℝ) * (B : ℝ) * e := by positivity
  have hmain : |μ.real (Y s) - ∫ x in C 0, seqTargetRate J₀ (fun l => f l x) (colors s) ∂μ| ≤
      (m : ℝ) * (B : ℝ) * e := by
    have hinit : ∫ x in C 0, seqTargetRate J₀ (fun l => f l x) (colors s) ∂μ =
        targetAt ⟨0, by omega⟩ (colors s) := by
      dsimp [targetAt]
      rw [hJ0_eq]
    rw [hinit]
    by_cases hslast : s.val + 1 < m
    · have hcs_mem : colors s ∈ Jset s := by simp [Jset]
      have hf_meas_s : ∀ l ∈ Jset s, Measurable (f l) := by
        intro l hl
        rcases Finset.mem_map.mp hl with ⟨t, _, rfl⟩
        exact hf_meas t
      have hf_nn_s : ∀ l ∈ Jset s, ∀ x ∈ C s.castSucc, 0 ≤ f l x := by
        intro l hl x hx
        rcases Finset.mem_map.mp hl with ⟨t, _, rfl⟩
        exact hf_nn t x (hC_anti s.castSucc hx)
      have hgrant := (single_grant_target_update μ (hC_meas s.castSucc) (hY_meas s) (hY_sub s)
        hcs_mem f hf_meas_s hf_nn_s).1
      have hgrant_err : |μ.real (Y s) - targetAt s (colors s)| ≤ (B : ℝ) * e := by
        dsimp [targetAt]
        rw [hgrant]
        exact (hstep_err s hslast).1
      have hdr := hdrift s s.val le_rfl
      have hle_m : ((s.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : s.val + 1 ≤ m)
      calc
        |μ.real (Y s) - targetAt ⟨0, by omega⟩ (colors s)|
          = |(μ.real (Y s) - targetAt s (colors s)) +
              (targetAt s (colors s) - targetAt ⟨0, by omega⟩ (colors s))| := by ring_nf
        _ ≤ |μ.real (Y s) - targetAt s (colors s)| +
              |targetAt s (colors s) - targetAt ⟨0, by omega⟩ (colors s)| := abs_add_le _ _
        _ ≤ (B : ℝ) * e + (s.val : ℝ) * ((B : ℝ) * e) := add_le_add hgrant_err hdr
        _ = ((s.val + 1 : ℕ) : ℝ) * ((B : ℝ) * e) := by push_cast; ring
        _ ≤ (m : ℝ) * ((B : ℝ) * e) := mul_le_mul_of_nonneg_right hle_m hBe_nn
        _ = (m : ℝ) * (B : ℝ) * e := by ring
    · have hs_val : s.val = m - 1 := by have := s.isLt; omega
      have hs_eq : s = ⟨m - 1, by omega⟩ := Fin.ext hs_val
      rw [hs_eq]
      have hJlast : Jset ⟨m - 1, by omega⟩ = {colors ⟨m - 1, by omega⟩} := by
        ext l
        simp only [Jset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨t, hle, rfl⟩
          have ht : t = ⟨m - 1, by omega⟩ :=
            Fin.ext (by have := t.isLt; simp [Fin.le_iff_val_le_val] at hle; omega)
          rw [ht]
        · rintro rfl
          exact ⟨⟨m - 1, by omega⟩, le_rfl, rfl⟩
      have htarget_last : targetAt ⟨m - 1, by omega⟩ (colors ⟨m - 1, by omega⟩) =
          μ.real (Y ⟨m - 1, by omega⟩) := by
        dsimp [targetAt]
        rw [hJlast, ← hY_last]
        simp [seqTargetRate_singleton, Measure.real]
      rw [← htarget_last]
      have hdr := hdrift ⟨m - 1, by omega⟩ (m - 1) le_rfl
      have hle_m : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
      calc
        |targetAt ⟨m - 1, by omega⟩ (colors ⟨m - 1, by omega⟩) -
            targetAt ⟨0, by omega⟩ (colors ⟨m - 1, by omega⟩)|
          ≤ ((m - 1 : ℕ) : ℝ) * ((B : ℝ) * e) := hdr
        _ ≤ (m : ℝ) * ((B : ℝ) * e) := mul_le_mul_of_nonneg_right hle_m hBe_nn
        _ = (m : ℝ) * (B : ℝ) * e := by ring
  exact ⟨hmain, by linarith⟩

/-- Threshold calibration matching `e_o = η / (2 * m * (d₀ + h + 2))` and
`e_f = δ / (2 * m * (d₀ + h + 2))` (Section B.1, lines 1427–1428). -/
theorem sequential_threshold_bound
    {m B d₀ h : ℕ} (hm : 1 ≤ m) (hB : B ≤ d₀ + h + 2)
    {τ e : ℝ} (he : 0 ≤ e)
    (he_le : e ≤ τ / (2 * (m : ℝ) * ((d₀ + h + 2 : ℕ) : ℝ))) :
    2 * (m : ℝ) * (B : ℝ) * e ≤ τ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hB_le : (B : ℝ) ≤ ((d₀ + h + 2 : ℕ) : ℝ) := by exact_mod_cast hB
  calc
    2 * (m : ℝ) * (B : ℝ) * e
      ≤ 2 * (m : ℝ) * ((d₀ + h + 2 : ℕ) : ℝ) * e := by
        have : 2 * (m : ℝ) * (B : ℝ) ≤ 2 * (m : ℝ) * ((d₀ + h + 2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hB_le (by positivity)
        exact mul_le_mul_of_nonneg_right this he
    _ ≤ 2 * (m : ℝ) * ((d₀ + h + 2 : ℕ) : ℝ) *
          (τ / (2 * (m : ℝ) * ((d₀ + h + 2 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left he_le (by positivity)
    _ = τ := mul_div_cancel₀ τ (by positivity)

end SequentialErrorPropagation

/-! ### Summation-by-Parts Prefix Test, Pigeonhole Empty Gap, and Doubled Budgets
(Section B.1, lines 1433–1458) -/

section PrefixTestAndBudgets

/-- Prefix weight difference `(∑_{s ≤ t} w₁ s) - (∑_{s ≤ t} w₂ s)` on `Fin M`. -/
def prefixWeightDiff {M : ℕ} (w₁ w₂ : Fin M → ℝ) (t : Fin M) : ℝ :=
  (∑ s ∈ Finset.univ.filter (fun s : Fin M => s ≤ t), w₁ s) -
  (∑ s ∈ Finset.univ.filter (fun s : Fin M => s ≤ t), w₂ s)

/-- Exact discrete summation-by-parts (Abel transformation) on `Finset.range (n + 1)`. -/
lemma sum_range_mul_eq_abel (n : ℕ) (G D : ℕ → ℝ) :
    ∑ t ∈ Finset.range (n + 1), G t * D t =
      G n * (∑ s ∈ Finset.range (n + 1), D s) +
      ∑ t ∈ Finset.range n, (G t - G (t + 1)) * (∑ s ∈ Finset.range (t + 1), D s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rw [Finset.sum_range_succ (fun t => (G t - G (t + 1)) * (∑ s ∈ Finset.range (t + 1), D s)) n]
    have hD : D (n + 1) =
        (∑ s ∈ Finset.range (n + 2), D s) - (∑ s ∈ Finset.range (n + 1), D s) := by
      rw [Finset.sum_range_succ]; ring
    rw [hD]
    ring

/-- **Summation-by-parts prefix test bound** (Section B.1, lines 1437–1438):
For `M ≥ 1` ordered logical atoms with bounded step values `|g t| ≤ 1` and any real weights
`w₁, w₂ : Fin M → ℝ`,
`|∑_{t < M} g_t (w₁ t - w₂ t)| ≤ 2 M max_{t < M} |∑_{s ≤ t} w₁ s - ∑_{s ≤ t} w₂ s|`. -/
theorem abs_sum_mul_diff_le_two_mul_max_prefix
    {M : ℕ} (hM : 1 ≤ M) (g w₁ w₂ : Fin M → ℝ)
    (hg : ∀ t : Fin M, |g t| ≤ 1) :
    let hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    |∑ t : Fin M, g t * (w₁ t - w₂ t)| ≤
      2 * (M : ℝ) * Finset.univ.sup' hne (fun t => |prefixWeightDiff w₁ w₂ t|) := by
  intro hne
  let Pmax : ℝ := Finset.univ.sup' hne (fun t => |prefixWeightDiff w₁ w₂ t|)
  have hP_le : ∀ t : Fin M, |prefixWeightDiff w₁ w₂ t| ≤ Pmax :=
    fun t => Finset.le_sup' (fun s => |prefixWeightDiff w₁ w₂ s|) (Finset.mem_univ t)
  have hP_nn : 0 ≤ Pmax := le_trans (abs_nonneg _) (hP_le ⟨0, by omega⟩)
  let G : ℕ → ℝ := fun t => if h : t < M then g ⟨t, h⟩ else 0
  let D : ℕ → ℝ := fun t => if h : t < M then w₁ ⟨t, h⟩ - w₂ ⟨t, h⟩ else 0
  have hpref_eq : ∀ (t : ℕ) (ht : t < M),
      (∑ s ∈ Finset.range (t + 1), D s) = prefixWeightDiff w₁ w₂ ⟨t, ht⟩ := by
    intro t ht
    unfold prefixWeightDiff
    rw [← Finset.sum_sub_distrib]
    let emb : Fin (t + 1) ↪ Fin M :=
      ⟨fun s => ⟨s.val, lt_of_lt_of_le s.isLt ht⟩,
       fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hfilt : Finset.univ.filter (fun s : Fin M => s ≤ ⟨t, ht⟩) =
        Finset.univ.map emb := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      constructor
      · intro hle
        have hslt : s.val < t + 1 := Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hle)
        exact ⟨⟨s.val, hslt⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        exact Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ a.isLt)
    rw [hfilt, Finset.sum_map, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsM : s.val < M := lt_of_lt_of_le s.isLt ht
    simp only [D, hsM, ↓reduceDIte]
    rfl
  have hsum_eq : (∑ t : Fin M, g t * (w₁ t - w₂ t)) =
      ∑ t ∈ Finset.range M, G t * D t := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [G, D, t.isLt]
  have hM_succ : M = (M - 1) + 1 := by omega
  change |∑ t : Fin M, g t * (w₁ t - w₂ t)| ≤ 2 * (M : ℝ) * Pmax
  have habel : (∑ t ∈ Finset.range M, G t * D t) =
      G (M - 1) * (∑ s ∈ Finset.range ((M - 1) + 1), D s) +
      ∑ t ∈ Finset.range (M - 1), (G t - G (t + 1)) * (∑ s ∈ Finset.range (t + 1), D s) := by
    conv_lhs => rw [hM_succ]
    exact sum_range_mul_eq_abel (M - 1) G D
  rw [hsum_eq, habel]
  have hlast_lt : M - 1 < M := by omega
  have hterm1 : |G (M - 1) * (∑ s ∈ Finset.range ((M - 1) + 1), D s)| ≤ Pmax := by
    rw [hpref_eq (M - 1) hlast_lt, abs_mul]
    have hG1 : |G (M - 1)| ≤ 1 := by simpa [G, hlast_lt] using hg ⟨M - 1, hlast_lt⟩
    calc
      |G (M - 1)| * |prefixWeightDiff w₁ w₂ ⟨M - 1, hlast_lt⟩|
        ≤ 1 * Pmax := mul_le_mul hG1 (hP_le _) (abs_nonneg _) zero_le_one
      _ = Pmax := one_mul Pmax
  have hterm2 : |∑ t ∈ Finset.range (M - 1),
      (G t - G (t + 1)) * (∑ s ∈ Finset.range (t + 1), D s)| ≤
      ((M - 1 : ℕ) : ℝ) * (2 * Pmax) := by
    calc
      |∑ t ∈ Finset.range (M - 1), (G t - G (t + 1)) * (∑ s ∈ Finset.range (t + 1), D s)|
        ≤ ∑ t ∈ Finset.range (M - 1), |(G t - G (t + 1)) * (∑ s ∈ Finset.range (t + 1), D s)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Finset.range (M - 1), 2 * Pmax := by
          refine Finset.sum_le_sum fun t ht => ?_
          have ht1 : t + 1 < M := by rw [Finset.mem_range] at ht; omega
          have ht0 : t < M := by omega
          rw [hpref_eq t ht0, abs_mul]
          have hdiff_G : |G t - G (t + 1)| ≤ 2 := by
            have h1 : |G t| ≤ 1 := by simpa [G, ht0] using hg ⟨t, ht0⟩
            have h2 : |G (t + 1)| ≤ 1 := by simpa [G, ht1] using hg ⟨t + 1, ht1⟩
            calc
              |G t - G (t + 1)| ≤ |G t| + |G (t + 1)| := abs_sub _ _
              _ ≤ 1 + 1 := add_le_add h1 h2
              _ = 2 := by norm_num
          exact mul_le_mul hdiff_G (hP_le _) (abs_nonneg _) (by positivity)
      _ = ((M - 1 : ℕ) : ℝ) * (2 * Pmax) := by simp
  calc
    |G (M - 1) * (∑ s ∈ Finset.range (M - 1 + 1), D s) +
        ∑ t ∈ Finset.range (M - 1), (G t - G (t + 1)) * (∑ s ∈ Finset.range (t + 1), D s)|
      ≤ |G (M - 1) * (∑ s ∈ Finset.range (M - 1 + 1), D s)| +
          |∑ t ∈ Finset.range (M - 1), (G t - G (t + 1)) * (∑ s ∈ Finset.range (t + 1), D s)| :=
        abs_add_le _ _
    _ ≤ Pmax + ((M - 1 : ℕ) : ℝ) * (2 * Pmax) := add_le_add hterm1 hterm2
    _ ≤ 2 * (M : ℝ) * Pmax := by
        have hMc : (M : ℝ) = ((M - 1 : ℕ) : ℝ) + 1 := by
          have : (M - 1) + 1 = M := by omega
          exact_mod_cast this.symm
        rw [hMc]; nlinarith

/-- Corollary (Section B.1, lines 1438–1439): if test discrepancy between an ordinary reader and
her representative is at least `e_o / 2`, then some prefix has discrepancy at least
`e_o / (4 M)`. -/
theorem exists_prefix_discrepancy_ge
    {M : ℕ} (hM : 1 ≤ M) (g w₁ w₂ : Fin M → ℝ)
    (hg : ∀ t : Fin M, |g t| ≤ 1)
    {e_o : ℝ} (hdisc : e_o / 2 ≤ |∑ t : Fin M, g t * (w₁ t - w₂ t)|) :
    ∃ t : Fin M, e_o / (4 * (M : ℝ)) ≤ |prefixWeightDiff w₁ w₂ t| := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hbound := abs_sum_mul_diff_le_two_mul_max_prefix hM g w₁ w₂ hg
  obtain ⟨t, _, ht_eq⟩ :=
    Finset.exists_mem_eq_sup' hne (fun s : Fin M => |prefixWeightDiff w₁ w₂ s|)
  refine ⟨t, ?_⟩
  have h1 : e_o / 2 ≤ 2 * (M : ℝ) * |prefixWeightDiff w₁ w₂ t| := by
    calc
      e_o / 2 ≤ |∑ s : Fin M, g s * (w₁ s - w₂ s)| := hdisc
      _ ≤ 2 * (M : ℝ) * Finset.univ.sup' hne (fun s => |prefixWeightDiff w₁ w₂ s|) := hbound
      _ = 2 * (M : ℝ) * |prefixWeightDiff w₁ w₂ t| := by rw [ht_eq]
  have hM_pos : (0 : ℝ) < 4 * (M : ℝ) := by
    have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    linarith
  rw [div_le_iff₀ hM_pos]
  linarith

/-- Helper: telescoping sum `∑_{m < d} (F (a + m + 1) - F (a + m)) = F (a + d) - F a`. -/
lemma sum_range_telescope (F : ℕ → ℝ) (a d : ℕ) :
    ∑ m ∈ Finset.range d, (F (a + m + 1) - F (a + m)) = F (a + d) - F a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : a + d + 1 = a + (d + 1) := by omega
    rw [h1]
    ring

/-- **Pigeonhole empty-gap lemma** (Section B.1, lines 1439–1440):
If `Reader` has `|Reader| ≤ k` (`k ≥ 1`) and two readers `r₁, r₂` differ in value by at least
`Δ > 0`, then in sorted order `σ : Fin |Reader| ≃ Reader` there exist two consecutive sorted
readers `σ i` and `σ (i + 1)` such that:
1. `val (σ (i + 1)) - val (σ i) ≥ Δ / k` (width at least `Δ / k`),
2. the open interval `(val (σ i), val (σ (i + 1)))` contains **none** of the readers' values, and
3. its midpoint `mid` strictly separates `r₁` and `r₂` with distance `≥ Δ / (2 k)` from every
   reader. -/
theorem exists_consecutive_empty_gap
    {Reader : Type*} [Fintype Reader]
    {k : ℕ} (hk : Fintype.card Reader ≤ k)
    (val : Reader → ℝ) {r₁ r₂ : Reader} {Δ : ℝ}
    (hΔ_pos : 0 < Δ) (hΔ : Δ ≤ |val r₁ - val r₂|) :
    let n := Fintype.card Reader
    ∃ (σ : Fin n ≃ Reader) (i : ℕ) (hi : i + 1 < n),
      Monotone (val ∘ σ) ∧
      Δ / (k : ℝ) ≤ val (σ ⟨i + 1, hi⟩) - val (σ ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
      (∀ r : Reader, val r ∉ Set.Ioo (val (σ ⟨i, Nat.lt_of_succ_lt hi⟩)) (val (σ ⟨i + 1, hi⟩))) ∧
      let mid := (val (σ ⟨i, Nat.lt_of_succ_lt hi⟩) + val (σ ⟨i + 1, hi⟩)) / 2
      ((val r₁ < mid ∧ mid < val r₂) ∨ (val r₂ < mid ∧ mid < val r₁)) ∧
      (∀ r : Reader, Δ / (2 * (k : ℝ)) ≤ |val r - mid|) := by
  intro n
  let eFin : Reader ≃ Fin n := Fintype.equivFin Reader
  let π : Equiv.Perm (Fin n) := Tuple.sort (val ∘ eFin.symm)
  let σ : Fin n ≃ Reader := π.trans eFin.symm
  have hmono : Monotone (val ∘ σ) := Tuple.monotone_sort (val ∘ eFin.symm)
  have hne_r : r₁ ≠ r₂ := by
    intro hEq; subst hEq; simp at hΔ; linarith
  let idx₁ : Fin n := σ.symm r₁
  let idx₂ : Fin n := σ.symm r₂
  have hne_idx : idx₁ ≠ idx₂ := fun h => hne_r (σ.symm.injective h)
  let a : Fin n := min idx₁ idx₂
  let b : Fin n := max idx₁ idx₂
  have hab_lt : a.val < b.val := by
    rcases lt_or_gt_of_ne hne_idx with hlt | hgt
    · simp [a, b, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      exact Fin.lt_def.mp hlt
    · simp [a, b, min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
      exact Fin.lt_def.mp hgt
  have hn_ge2 : 2 ≤ n := by have := b.isLt; omega
  have hk_ge2 : 2 ≤ k := le_trans hn_ge2 hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hspan : Δ ≤ val (σ b) - val (σ a) := by
    rcases le_total idx₁ idx₂ with hle | hle
    · have ha : σ a = r₁ := by simp [a, idx₁, min_eq_left hle]
      have hb : σ b = r₂ := by simp [b, idx₂, max_eq_right hle]
      have hord : val r₁ ≤ val r₂ := by
        rw [← ha, ← hb]; exact hmono (by simp [a, b])
      rw [ha, hb]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hord)] at hΔ
      exact hΔ
    · have ha : σ a = r₂ := by simp [a, idx₂, min_eq_right hle]
      have hb : σ b = r₁ := by simp [b, idx₁, max_eq_left hle]
      have hord : val r₂ ≤ val r₁ := by
        rw [← ha, ← hb]; exact hmono (by simp [a, b])
      rw [ha, hb]
      rw [abs_of_nonneg (sub_nonneg.mpr hord)] at hΔ
      exact hΔ
  let d : ℕ := b.val - a.val
  have hd_pos : 0 < d := by omega
  have hd_le_k : (d : ℝ) ≤ (k : ℝ) := by
    have : d ≤ k := by have := b.isLt; omega
    exact_mod_cast this
  let F : ℕ → ℝ := fun j => if h : j < n then val (σ ⟨j, h⟩) else 0
  have htel : ∑ m ∈ Finset.range d, (F (a.val + m + 1) - F (a.val + m)) =
      val (σ b) - val (σ a) := by
    rw [sum_range_telescope F a.val d]
    have habd : a.val + d = b.val := by omega
    rw [habd]
    simp [F, a.isLt, b.isLt]
  have hex_m : ∃ m ∈ Finset.range d, Δ / (k : ℝ) ≤ F (a.val + m + 1) - F (a.val + m) := by
    by_contra hnot
    push Not at hnot
    have hsum_lt : ∑ m ∈ Finset.range d, (F (a.val + m + 1) - F (a.val + m)) <
        ∑ _m ∈ Finset.range d, Δ / (k : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hd_pos.ne') hnot
    rw [htel] at hsum_lt
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lt
    have hdk : (d : ℝ) * (Δ / (k : ℝ)) ≤ Δ := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ hk_pos).mpr (by nlinarith)
    linarith
  obtain ⟨m, hm_range, hm_gap⟩ := hex_m
  rw [Finset.mem_range] at hm_range
  let i : ℕ := a.val + m
  have hi : i + 1 < n := by have := b.isLt; omega
  have hi0 : i < n := Nat.lt_of_succ_lt hi
  have hgap : Δ / (k : ℝ) ≤ val (σ ⟨i + 1, hi⟩) - val (σ ⟨i, hi0⟩) := by
    simpa [F, i, hi, hi0] using hm_gap
  have hgap_pos : 0 < val (σ ⟨i + 1, hi⟩) - val (σ ⟨i, hi0⟩) :=
    lt_of_lt_of_le (div_pos hΔ_pos hk_pos) hgap
  refine ⟨σ, i, hi, hmono, hgap, ?_, ?_, ?_⟩
  · intro r ⟨hleft, hright⟩
    let j : Fin n := σ.symm r
    have hr_eq : r = σ j := (σ.apply_symm_apply r).symm
    rw [hr_eq] at hleft hright
    by_cases hji : j.val ≤ i
    · have hle : val (σ j) ≤ val (σ ⟨i, hi0⟩) :=
        hmono (Fin.le_iff_val_le_val.mpr hji)
      linarith
    · have hge : i + 1 ≤ j.val := by omega
      have hle : val (σ ⟨i + 1, hi⟩) ≤ val (σ j) :=
        hmono (Fin.le_iff_val_le_val.mpr hge)
      linarith
  · let mid := (val (σ ⟨i, hi0⟩) + val (σ ⟨i + 1, hi⟩)) / 2
    have ha_le : val (σ a) ≤ val (σ ⟨i, hi0⟩) :=
      hmono (Fin.le_iff_val_le_val.mpr (by dsimp [i]; omega))
    have hb_ge : val (σ ⟨i + 1, hi⟩) ≤ val (σ b) :=
      hmono (Fin.le_iff_val_le_val.mpr (by dsimp [i, d] at *; omega))
    have ha_lt_mid : val (σ a) < mid := by dsimp [mid]; linarith
    have hmid_lt_b : mid < val (σ b) := by dsimp [mid]; linarith
    rcases le_total idx₁ idx₂ with hle | hle
    · have ha : σ a = r₁ := by simp [a, idx₁, min_eq_left hle]
      have hb : σ b = r₂ := by simp [b, idx₂, max_eq_right hle]
      rw [ha] at ha_lt_mid; rw [hb] at hmid_lt_b
      exact Or.inl ⟨ha_lt_mid, hmid_lt_b⟩
    · have ha : σ a = r₂ := by simp [a, idx₂, min_eq_right hle]
      have hb : σ b = r₁ := by simp [b, idx₁, max_eq_left hle]
      rw [ha] at ha_lt_mid; rw [hb] at hmid_lt_b
      exact Or.inr ⟨ha_lt_mid, hmid_lt_b⟩
  · intro r
    let j : Fin n := σ.symm r
    have hr_eq : r = σ j := (σ.apply_symm_apply r).symm
    rw [hr_eq]
    by_cases hji : j.val ≤ i
    · have hle : val (σ j) ≤ val (σ ⟨i, hi0⟩) :=
        hmono (Fin.le_iff_val_le_val.mpr hji)
      have hsub : (val (σ ⟨i, hi0⟩) + val (σ ⟨i + 1, hi⟩)) / 2 - val (σ j) ≥
          (val (σ ⟨i + 1, hi⟩) - val (σ ⟨i, hi0⟩)) / 2 := by linarith
      have habs : |val (σ j) - (val (σ ⟨i, hi0⟩) + val (σ ⟨i + 1, hi⟩)) / 2| =
          (val (σ ⟨i, hi0⟩) + val (σ ⟨i + 1, hi⟩)) / 2 - val (σ j) := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [habs]
      calc
        Δ / (2 * (k : ℝ)) = (Δ / (k : ℝ)) / 2 := by ring
        _ ≤ (val (σ ⟨i + 1, hi⟩) - val (σ ⟨i, hi0⟩)) / 2 := by linarith
        _ ≤ (val (σ ⟨i, hi0⟩) + val (σ ⟨i + 1, hi⟩)) / 2 - val (σ j) := hsub
    · have hge : i + 1 ≤ j.val := by omega
      have hle : val (σ ⟨i + 1, hi⟩) ≤ val (σ j) :=
        hmono (Fin.le_iff_val_le_val.mpr hge)
      have hsub : val (σ j) - (val (σ ⟨i, hi0⟩) + val (σ ⟨i + 1, hi⟩)) / 2 ≥
          (val (σ ⟨i + 1, hi⟩) - val (σ ⟨i, hi0⟩)) / 2 := by linarith
      have habs : |val (σ j) - (val (σ ⟨i, hi0⟩) + val (σ ⟨i + 1, hi⟩)) / 2| =
          val (σ j) - (val (σ ⟨i, hi0⟩) + val (σ ⟨i + 1, hi⟩)) / 2 :=
        abs_of_nonneg (by linarith)
      rw [habs]
      calc
        Δ / (2 * (k : ℝ)) = (Δ / (k : ℝ)) / 2 := by ring
        _ ≤ (val (σ ⟨i + 1, hi⟩) - val (σ ⟨i, hi0⟩)) / 2 := by linarith
        _ ≤ val (σ j) - (val (σ ⟨i, hi0⟩) + val (σ ⟨i + 1, hi⟩)) / 2 := hsub

/-- Number of nonempty equivalence classes induced by a class label `cls : Reader → α`. -/
def numReaderClasses {Reader α : Type*} [Fintype Reader] [DecidableEq α]
    (cls : Reader → α) : ℕ :=
  (Finset.univ.image cls).card

/-- Splitting every reader class at threshold `mid` (Section B.1, lines 1440–1442). -/
noncomputable def refineClassesAt {Reader α : Type*}
    (cls : Reader → α) (val : Reader → ℝ) (mid : ℝ) (r : Reader) : α × Bool :=
  open Classical in
  (cls r, if val r < mid then true else false)

/-- Splitting every class at `mid` at most doubles the number of classes, and whenever `r₁, r₂`
previously shared a class (`cls r₁ = cls r₂`) and lie on opposite sides of `mid`, the number of
classes increases strictly by at least `1` (Section B.1, lines 1440–1442 and 1736–1737). -/
theorem refineClassesAt_card_bounds
    {Reader α : Type*} [Fintype Reader] [DecidableEq α]
    (cls : Reader → α) (val : Reader → ℝ) (mid : ℝ) :
    numReaderClasses (refineClassesAt cls val mid) ≤ 2 * numReaderClasses cls ∧
    (∀ {r₁ r₂ : Reader}, cls r₁ = cls r₂ →
      ((val r₁ < mid ∧ mid < val r₂) ∨ (val r₂ < mid ∧ mid < val r₁)) →
      numReaderClasses cls + 1 ≤ numReaderClasses (refineClassesAt cls val mid)) := by
  classical
  let C_old : Finset α := Finset.univ.image cls
  let C_new : Finset (α × Bool) := Finset.univ.image (refineClassesAt cls val mid)
  constructor
  · have hsub : C_new ⊆ C_old ×ˢ (Finset.univ : Finset Bool) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem cls (Finset.mem_univ r), Finset.mem_univ _⟩
    calc
      numReaderClasses (refineClassesAt cls val mid)
        ≤ (C_old ×ˢ (Finset.univ : Finset Bool)).card := Finset.card_le_card hsub
      _ = C_old.card * 2 := by simp
      _ = 2 * numReaderClasses cls := by unfold numReaderClasses; ring
  · intro r₁ r₂ hsame hsep
    let c₀ : α := cls r₁
    have hproj : C_new.image Prod.fst = C_old := by
      ext c
      simp [C_new, C_old, refineClassesAt]
    have htrue : (c₀, true) ∈ C_new := by
      rcases hsep with ⟨h1, _⟩ | ⟨h2, _⟩
      · refine Finset.mem_image.mpr ⟨r₁, Finset.mem_univ _, ?_⟩
        dsimp [refineClassesAt, c₀]; simp only [h1, ↓reduceIte]
      · refine Finset.mem_image.mpr ⟨r₂, Finset.mem_univ _, ?_⟩
        dsimp [refineClassesAt, c₀]; simp only [hsame, h2, ↓reduceIte]
    have hfalse : (c₀, false) ∈ C_new := by
      rcases hsep with ⟨_, h2⟩ | ⟨_, h1⟩
      · refine Finset.mem_image.mpr ⟨r₂, Finset.mem_univ _, ?_⟩
        have hn : ¬ val r₂ < mid := not_lt_of_gt h2
        dsimp [refineClassesAt, c₀]; simp only [hsame, hn, ↓reduceIte]
      · refine Finset.mem_image.mpr ⟨r₁, Finset.mem_univ _, ?_⟩
        have hn : ¬ val r₁ < mid := not_lt_of_gt h1
        dsimp [refineClassesAt, c₀]; simp only [hn, ↓reduceIte]
    have hne_pair : (c₀, true) ≠ (c₀, false) := by simp
    have hsurj : (C_new.erase (c₀, false)).image Prod.fst = C_old := by
      refine Finset.Subset.antisymm ?_ ?_
      · rw [← hproj]
        exact Finset.image_subset_image (Finset.erase_subset _ _)
      · intro c hc
        rw [← hproj] at hc
        rcases Finset.mem_image.mp hc with ⟨⟨c', b⟩, hmem, rfl⟩
        by_cases hEq : (c', b) = (c₀, false)
        · injection hEq with hc' hb'
          subst hc' hb'
          exact Finset.mem_image.mpr ⟨(c₀, true),
            Finset.mem_erase.mpr ⟨hne_pair, htrue⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨(c', b), Finset.mem_erase.mpr ⟨hEq, hmem⟩, rfl⟩
    have hle : C_old.card ≤ (C_new.erase (c₀, false)).card := by
      rw [← hsurj]
      exact Finset.card_image_le
    have herase : (C_new.erase (c₀, false)).card + 1 = C_new.card :=
      Finset.card_erase_add_one hfalse
    unfold numReaderClasses
    change C_old.card + 1 ≤ C_new.card
    omega

/-- Because the partition of `≤ k` readers persists across attempts and strictly increases its
number of classes from `≥ 1` to `≤ k` at every failed test, at most `k - 1` failures can ever
occur (Section B.1, lines 1441–1442). -/
theorem max_refinement_failures_le
    {k T : ℕ} (n_cls : Fin (T + 1) → ℕ)
    (h_init : 1 ≤ n_cls 0)
    (h_step : ∀ t : Fin T, n_cls t.castSucc + 1 ≤ n_cls t.succ)
    (h_top : n_cls ⟨T, Nat.lt_succ_self T⟩ ≤ k) :
    T ≤ k - 1 := by
  have hgrow : ∀ d : Fin (T + 1), 1 + d.val ≤ n_cls d := by
    intro d
    induction d using Fin.induction with
    | zero => simpa using h_init
    | succ t ih =>
      have h1 := h_step t
      simp only [Fin.val_castSucc] at ih
      simp only [Fin.val_succ]
      omega
  have hT : 1 + T ≤ n_cls ⟨T, Nat.lt_succ_self T⟩ := hgrow ⟨T, Nat.lt_succ_self T⟩
  have hkT : 1 + T ≤ k := le_trans hT h_top
  omega

/-- Geometric sum of doubled budgets (Section B.1, line 1454 & Section B.5, line 1859):
if `2 * B t ≤ B (t + 1)` for every `t < L`, then `∑_{t = 0}^L B t ≤ 2 * B L`. -/
theorem sum_doubled_budgets_le :
    ∀ (L : ℕ) (B : ℕ → ℕ), (∀ t < L, 2 * B t ≤ B (t + 1)) →
      ∑ t ∈ Finset.range (L + 1), B t ≤ 2 * B L
  | 0, B, _ => by
    have h0 : Finset.range (0 + 1) = {0} := rfl
    rw [h0, Finset.sum_singleton]
    omega
  | L + 1, B, hdouble => by
    have ih := sum_doubled_budgets_le L B (fun t ht => hdouble t (Nat.lt_succ_of_lt ht))
    have hlast := hdouble L (Nat.lt_succ_self L)
    rw [Finset.sum_range_succ]
    omega

/-- Number of budget-doubling attempts: if `1 ≤ B 0`, `2 * B t ≤ B (t + 1)` for `t < L`, and
`B L ≤ 2 * k` (`k ≥ 1`), then `2^L ≤ 2 * k` and `L ≤ Nat.clog 2 (2 * k)`
(Section B.1, line 1444). -/
theorem doubled_attempts_count_le
    {k L : ℕ} (_hk : 1 ≤ k) (B : ℕ → ℕ)
    (h0 : 1 ≤ B 0)
    (hdouble : ∀ t < L, 2 * B t ≤ B (t + 1))
    (htop : B L ≤ 2 * k) :
    2 ^ L ≤ 2 * k ∧ L ≤ Nat.clog 2 (2 * k) := by
  have hpow : ∀ t ≤ L, 2 ^ t ≤ B t := by
    intro t ht
    induction t with
    | zero => simpa using h0
    | succ t ih =>
      have h1 := ih (Nat.le_of_succ_le ht)
      have h2 := hdouble t (Nat.lt_of_succ_le ht)
      rw [pow_succ']
      omega
  have h2L : 2 ^ L ≤ 2 * k := (hpow L le_rfl).trans htop
  have hclog : L ≤ Nat.clog 2 (2 * k) := by
    calc
      L = Nat.clog 2 (2 ^ L) := (Nat.clog_pow 2 L one_lt_two).symm
      _ ≤ Nat.clog 2 (2 * k) := Nat.clog_mono_right 2 h2L
  exact ⟨h2L, hclog⟩

/-- Per-attempt and cumulative query cost bounds under budget doubling and sublinear exceptional
count `(h + 1) * R ≤ k` (reflecting `R < k^{0.95}` and `h + 1 = o(k^{0.05})`,
Section B.1, lines 1453–1457):
1. In one attempt with `R` representatives, `h` exceptional steps at `≤ h + 1` factor and `k`
   ordinary steps satisfy `h * k * (h + 1) * R + k^2 * R ≤ 2 * k^2 * R` whenever `h * (h + 1) ≤ k`.
2. Charging `F ≤ 2 * R` failures at `k * (h + 1) * R` each costs `F * (k * (h + 1) * R) ≤ 2 * k^2 * R`
   whenever `(h + 1) * R ≤ k`. -/
theorem attempt_grant_and_failure_cost_le
    {k h R F : ℕ}
    (hh_sq : h * (h + 1) ≤ k)
    (hhR : (h + 1) * R ≤ k)
    (hF : F ≤ 2 * R) :
    h * k * (h + 1) * R + k ^ 2 * R ≤ 2 * k ^ 2 * R ∧
    F * (k * (h + 1) * R) ≤ 2 * k ^ 2 * R := by
  constructor
  · have h1 : h * k * (h + 1) * R = (h * (h + 1)) * (k * R) := by ring
    have h2 : (h * (h + 1)) * (k * R) ≤ k * (k * R) :=
      Nat.mul_le_mul_right (k * R) hh_sq
    nlinarith
  · have h1 : F * (k * (h + 1) * R) = (F * k) * ((h + 1) * R) := by ring
    have h2 : (F * k) * ((h + 1) * R) ≤ (F * k) * k :=
      Nat.mul_le_mul_left (F * k) hhR
    have h3 : (F * k) * k ≤ (2 * R * k) * k :=
      Nat.mul_le_mul_right k (Nat.mul_le_mul_right k hF)
    nlinarith

/-- Connecting Section B.1's separating prefix gap `e_o / (4 M k)` (where
`e_o = η / (2 m (d₀ + h + 2))`) to Section B.4's polynomial lower bound `η / P₀^{a₀}`
(Section B.1, lines 1450–1451): whenever `1 ≤ 8 M k m (d₀ + h + 2) ≤ P₀^{a₀}` and `0 ≤ η`,
`η / P₀^{a₀} ≤ e_o / (4 M k)`. -/
theorem separating_prefix_gap_ge_inv_poly
    {M k m d₀ h P₀ a₀ : ℕ} {η : ℝ}
    (hM : 1 ≤ M) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hη : 0 ≤ η)
    (hpoly : 8 * M * k * m * (d₀ + h + 2) ≤ P₀ ^ a₀) :
    let e_o := η / (2 * (m : ℝ) * ((d₀ + h + 2 : ℕ) : ℝ))
    η / ((P₀ : ℝ) ^ a₀) ≤ e_o / (4 * (M : ℝ) * (k : ℝ)) := by
  intro e_o
  have hdenom_pos : 0 < 8 * M * k * m * (d₀ + h + 2) := by positivity
  have hP_pos : (0 : ℝ) < (P₀ : ℝ) ^ a₀ := by
    have : 0 < P₀ ^ a₀ := lt_of_lt_of_le hdenom_pos hpoly
    exact_mod_cast this
  have hdenom_real : 8 * (M : ℝ) * (k : ℝ) * (m : ℝ) * ((d₀ + h + 2 : ℕ) : ℝ) ≤ (P₀ : ℝ) ^ a₀ := by
    exact_mod_cast hpoly
  have hEq : e_o / (4 * (M : ℝ) * (k : ℝ)) =
      η / (8 * (M : ℝ) * (k : ℝ) * (m : ℝ) * ((d₀ + h + 2 : ℕ) : ℝ)) := by
    dsimp [e_o]
    rw [div_div]
    ring
  rw [hEq]
  have hd_real_pos : (0 : ℝ) < 8 * (M : ℝ) * (k : ℝ) * (m : ℝ) * ((d₀ + h + 2 : ℕ) : ℝ) := by
    exact_mod_cast hdenom_pos
  exact div_le_div_of_nonneg_left hη hd_real_pos hdenom_real

end PrefixTestAndBudgets

/-! ## Section B.3 (`sec:B.3`, pp. 31–32): Quota-Doubling Pairing and Triple-Count Charging -/

section QuotaDoublingPairing

/-- Number of opposite-side readers `d = min q ⌊t / s⌋` assigned to each smaller-side reader at a
mixed title with smaller-side size `s ≤ t` and current quota `q` (Section B.3, line 1620). -/
def pairingDegree (q s t : ℕ) : ℕ :=
  min q (t / s)

/-- Updated quota for the active smaller side: doubles `q ↦ 2 q` iff `d = q`
(Section B.3, line 1621). -/
def nextQuota (q s t : ℕ) : ℕ :=
  if pairingDegree q s t = q then 2 * q else q

lemma pairingDegree_le_quota (q s t : ℕ) : pairingDegree q s t ≤ q :=
  Nat.min_le_left q (t / s)

lemma pairingDegree_le_div (q s t : ℕ) : pairingDegree q s t ≤ t / s :=
  Nat.min_le_right q (t / s)

lemma mul_pairingDegree_le (q s t : ℕ) : s * pairingDegree q s t ≤ t := by
  calc
    s * pairingDegree q s t ≤ s * (t / s) := Nat.mul_le_mul_left s (pairingDegree_le_div q s t)
    _ ≤ t := Nat.mul_div_le t s

/-- Constructive disjoint-target assignment at a mixed title (Section B.3, lines 1619–1622):
for smaller-side reader set `smallSide` and opposite-side reader set `largeSide` with
`smallSide.card ≤ largeSide.card`, every reader `u ∈ smallSide` can be assigned a subset
`targets u ⊆ largeSide` of size `d = min q (|largeSide| / |smallSide|)` such that the target sets
are pairwise disjoint across `smallSide`, producing `|smallSide| * d ≤ |largeSide|` triples. -/
theorem exists_disjoint_opposite_targets
    {Buyer : Type*} [DecidableEq Buyer]
    (smallSide largeSide : Finset Buyer) (q : ℕ)
    (_hle : smallSide.card ≤ largeSide.card) :
    let s := smallSide.card
    let t := largeSide.card
    let d := pairingDegree q s t
    ∃ targets : Buyer → Finset Buyer,
      (∀ u ∈ smallSide, targets u ⊆ largeSide ∧ (targets u).card = d) ∧
      (∀ u ∉ smallSide, targets u = ∅) ∧
      (∀ u₁ ∈ smallSide, ∀ u₂ ∈ smallSide, u₁ ≠ u₂ → Disjoint (targets u₁) (targets u₂)) ∧
      (smallSide.biUnion (fun u => (targets u).image (fun v => (u, v)))).card = s * d ∧
      s * d ≤ t := by
  intro s t d
  by_cases hs0 : s = 0
  · have hempty : smallSide = ∅ := Finset.card_eq_zero.mp hs0
    refine ⟨fun _ => ∅, ?_, ?_, ?_, ?_, by simp [hs0]⟩
    · intro u hu; rw [hempty] at hu; exact False.elim (Finset.notMem_empty u hu)
    · intro _ _; rfl
    · intro u₁ hu₁; rw [hempty] at hu₁; exact False.elim (Finset.notMem_empty u₁ hu₁)
    · simp [hempty, hs0]
  · let eS : smallSide ≃ Fin s := Finset.equivFin smallSide
    let eL : largeSide ≃ Fin t := Finset.equivFin largeSide
    have hsd_le : s * d ≤ t := mul_pairingDegree_le q s t
    let blockIdx : Fin s → Finset (Fin t) := fun i =>
      Finset.univ.filter (fun j : Fin t => i.val * d ≤ j.val ∧ j.val < (i.val + 1) * d)
    have hblock_card : ∀ i : Fin s, (blockIdx i).card = d := by
      intro i
      have htop : (i.val + 1) * d ≤ t := by
        calc
          (i.val + 1) * d ≤ s * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.isLt)
          _ ≤ t := hsd_le
      have hexp : (i.val + 1) * d = i.val * d + d := by ring
      let emb : Fin d ↪ Fin t :=
        ⟨fun r => ⟨i.val * d + r.val, by have := r.isLt; omega⟩,
         fun r₁ r₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      have hEq : blockIdx i = Finset.univ.map emb := by
        ext j
        simp only [blockIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨⟨j.val - i.val * d, by omega⟩, ?_⟩
          apply Fin.ext
          change i.val * d + (j.val - i.val * d) = j.val
          omega
        · rintro ⟨r, rfl⟩
          change i.val * d ≤ i.val * d + r.val ∧ i.val * d + r.val < (i.val + 1) * d
          have := r.isLt
          omega
      rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hblock_disj : ∀ i₁ i₂ : Fin s, i₁ ≠ i₂ → Disjoint (blockIdx i₁) (blockIdx i₂) := by
      intro i₁ i₂ hne
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      simp only [blockIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have : (i₁.val + 1) * d ≤ i₂.val * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hlt)
        omega
      · have : (i₂.val + 1) * d ≤ i₁.val * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hgt)
        omega
    let embL : Fin t ↪ Buyer :=
      ⟨fun j => (eL.symm j).1,
       fun j₁ j₂ h => eL.symm.injective (Subtype.ext h)⟩
    let targets : Buyer → Finset Buyer := fun u =>
      if hu : u ∈ smallSide then (blockIdx (eS ⟨u, hu⟩)).map embL else ∅
    have hsub_card : ∀ u ∈ smallSide, targets u ⊆ largeSide ∧ (targets u).card = d := by
      intro u hu
      dsimp [targets]
      simp only [hu, ↓reduceDIte]
      refine ⟨?_, ?_⟩
      · intro v hv
        rcases Finset.mem_map.mp hv with ⟨j, _, rfl⟩
        exact (eL.symm j).2
      · rw [Finset.card_map, hblock_card]
    have hout : ∀ u ∉ smallSide, targets u = ∅ := by
      intro u hu; simp [targets, hu]
    have hdisj : ∀ u₁ ∈ smallSide, ∀ u₂ ∈ smallSide, u₁ ≠ u₂ →
        Disjoint (targets u₁) (targets u₂) := by
      intro u₁ hu₁ u₂ hu₂ hne
      dsimp [targets]
      simp only [hu₁, hu₂, ↓reduceDIte]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rcases Finset.mem_map.mp hv₁ with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_map.mp hv₂ with ⟨j₂, hj₂, hEq⟩
      have hjEq : j₁ = j₂ := embL.injective hEq.symm
      subst hjEq
      have hne_idx : eS ⟨u₁, hu₁⟩ ≠ eS ⟨u₂, hu₂⟩ := by
        intro hIdx
        exact hne (congrArg Subtype.val (eS.injective hIdx))
      exact Finset.disjoint_left.mp (hblock_disj _ _ hne_idx) hj₁ hj₂
    have hpairs_card :
        (smallSide.biUnion (fun u => (targets u).image (fun v => (u, v)))).card = s * d := by
      rw [Finset.card_biUnion]
      · have hsum : (∑ u ∈ smallSide, ((targets u).image (fun v => (u, v))).card) =
            ∑ _u ∈ smallSide, d := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
          exact (hsub_card u hu).2
        rw [hsum, Finset.sum_const, smul_eq_mul]
      · intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨v₁, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨v₂, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm
    exact ⟨targets, hsub_card, hout, hdisj, hpairs_card, hsd_le⟩

/-- State of one title in the quota-doubling mixed-title elimination process of Section B.3:
`a, b` are the active open reader counts on the two sides, and `qA, qB` are their quotas. -/
structure TitlePairingState where
  a : ℕ
  b : ℕ
  qA : ℕ
  qB : ℕ
deriving DecidableEq, Repr

namespace TitlePairingState

/-- A title is mixed when both sides still have at least one open reader. -/
def isMixed (st : TitlePairingState) : Prop :=
  1 ≤ st.a ∧ 1 ≤ st.b

/-- Number of comparison triples generated at this title in the current round
(Section B.3, lines 1620–1622). -/
def roundTriples (st : TitlePairingState) : ℕ :=
  if st.a = 0 ∨ st.b = 0 then 0
  else if st.a ≤ st.b then st.a * pairingDegree st.qA st.a st.b
  else st.b * pairingDegree st.qB st.b st.a

/-- Whether the current round at this title is active and doubles the smaller side's quota. -/
def isDoublingRound (st : TitlePairingState) : Prop :=
  1 ≤ st.a ∧ 1 ≤ st.b ∧
  (if st.a ≤ st.b then pairingDegree st.qA st.a st.b = st.qA
   else pairingDegree st.qB st.b st.a = st.qB)

/-- Whether Side A is the active smaller side and doubles its quota `qA` in this round. -/
def doublesA (st : TitlePairingState) : Prop :=
  1 ≤ st.a ∧ 1 ≤ st.b ∧ st.a ≤ st.b ∧ pairingDegree st.qA st.a st.b = st.qA

/-- Whether Side B is the active smaller side and doubles its quota `qB` in this round. -/
def doublesB (st : TitlePairingState) : Prop :=
  1 ≤ st.a ∧ 1 ≤ st.b ∧ st.b < st.a ∧ pairingDegree st.qB st.b st.a = st.qB

lemma isDoublingRound_iff (st : TitlePairingState) :
    st.isDoublingRound ↔ st.doublesA ∨ st.doublesB := by
  unfold isDoublingRound doublesA doublesB
  by_cases hab : st.a ≤ st.b
  · simp [hab, show ¬ st.b < st.a by omega]
  · simp [hab, show st.b < st.a by omega]

lemma roundTriples_le_add (st : TitlePairingState) :
    st.roundTriples ≤ st.a + st.b := by
  unfold roundTriples
  split_ifs with h0 hab
  · omega
  · exact (mul_pairingDegree_le st.qA st.a st.b).trans (by omega)
  · exact (mul_pairingDegree_le st.qB st.b st.a).trans (by omega)

end TitlePairingState

/-- Across at most `k` titles, when each title's two disjoint open reader sets lie inside a set of
at most `k` buyers (`a_l + b_l ≤ k`), the total number of triples in one round satisfies `M ≤ k²`
(Section B.3, line 1622). -/
theorem round_triples_sum_le_sq
    {Title : Type*} [Fintype Title] {k : ℕ}
    (htitles : Fintype.card Title ≤ k)
    (st : Title → TitlePairingState)
    (hreaders : ∀ l : Title, (st l).a + (st l).b ≤ k) :
    ∑ l : Title, (st l).roundTriples ≤ k ^ 2 := by
  calc
    ∑ l : Title, (st l).roundTriples
      ≤ ∑ _l : Title, k :=
        Finset.sum_le_sum fun l _ => ((st l).roundTriples_le_add).trans (hreaders l)
    _ = Fintype.card Title * k := by simp
    _ ≤ k * k := Nat.mul_le_mul_right k htitles
    _ = k ^ 2 := by ring

/-- Valid one-round transition at a title (Section B.3, lines 1620–1621 & 1652–1653):
incidences only close (`a' ≤ a`, `b' ≤ b`), quotas update according to `nextQuota`, and every
smaller-side reader who survives the round closes all `d` of her disjoint assigned opponents
(`a' * d ≤ b - b'` when `a ≤ b`, and `b' * d ≤ a - a'` when `b < a`). -/
def ValidTitleStep (st st' : TitlePairingState) : Prop :=
  st'.a ≤ st.a ∧ st'.b ≤ st.b ∧
  (if st.a = 0 ∨ st.b = 0 then
     st'.qA = st.qA ∧ st'.qB = st.qB
   else if st.a ≤ st.b then
     st'.qA = nextQuota st.qA st.a st.b ∧
     st'.qB = st.qB ∧
     st'.a * pairingDegree st.qA st.a st.b ≤ st.b - st'.b
   else
     st'.qA = st.qA ∧
     st'.qB = nextQuota st.qB st.b st.a ∧
     st'.b * pairingDegree st.qB st.b st.a ≤ st.a - st'.a)

/-- Concrete `Finset` realization of `ValidTitleStep`: if `A' ⊆ A` and `B' ⊆ B` and every pair
`(u, v)` with `v ∈ targets u` loses at least one side (`u ∉ small'` or `v ∉ large'`), then the
cardinalities satisfy `|small'| * d ≤ |large| - |large'|`. -/
lemma card_survivors_mul_deg_le_closures
    {Buyer : Type*} [DecidableEq Buyer]
    {small large small' large' : Finset Buyer} {d : ℕ}
    (hsmall' : small' ⊆ small) (hlarge' : large' ⊆ large)
    (targets : Buyer → Finset Buyer)
    (htarg : ∀ u ∈ small, targets u ⊆ large ∧ (targets u).card = d)
    (hdisj : ∀ u₁ ∈ small, ∀ u₂ ∈ small, u₁ ≠ u₂ → Disjoint (targets u₁) (targets u₂))
    (hclose : ∀ u ∈ small, ∀ v ∈ targets u, u ∉ small' ∨ v ∉ large') :
    small'.card * d ≤ large.card - large'.card := by
  let closedSet : Finset Buyer := small'.biUnion targets
  have hsub : closedSet ⊆ large \ large' := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨u, hu', hvu⟩
    have hu : u ∈ small := hsmall' hu'
    refine Finset.mem_sdiff.mpr ⟨(htarg u hu).1 hvu, ?_⟩
    rcases hclose u hu v hvu with hunot | hvnot
    · exact False.elim (hunot hu')
    · exact hvnot
  have hcard : closedSet.card = small'.card * d := by
    dsimp [closedSet]
    rw [Finset.card_biUnion]
    · have hsum : (∑ u ∈ small', (targets u).card) = ∑ _u ∈ small', d :=
        Finset.sum_congr rfl fun u hu' => (htarg u (hsmall' hu')).2
      rw [hsum, Finset.sum_const, smul_eq_mul]
    · intro u₁ hu₁ u₂ hu₂ hne
      exact hdisj u₁ (hsmall' hu₁) u₂ (hsmall' hu₂) hne
  calc
    small'.card * d = closedSet.card := hcard.symm
    _ ≤ (large \ large').card := Finset.card_le_card hsub
    _ = large.card - large'.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hlarge']

/-- Key algebraic lemma for non-doubling rounds (Section B.3, lines 1656–1657):
for `1 ≤ s ≤ t`, `s' ≤ s`, `t' ≤ t`, and `s' * (t / s) ≤ t - t'`:
1. Either at least half the smaller side departs (`2 * s' ≤ s`), or the survivors close strictly
   more than `t / 4` opposite-side incidences (`t < 4 * (t - t')`).
2. In **both** cases, the product of side sizes strictly halves: `2 * (s' * t') < s * t`. -/
lemma nonDoubling_side_reduction
    {s t s' t' : ℕ} (hs : 1 ≤ s) (hst : s ≤ t)
    (hs' : s' ≤ s) (ht' : t' ≤ t)
    (hclose : s' * (t / s) ≤ t - t') :
    (2 * s' ≤ s ∨ t < 4 * (t - t')) ∧ 2 * (s' * t') < s * t := by
  let d₀ : ℕ := t / s
  let r₀ : ℕ := t % s
  have hd₀_pos : 1 ≤ d₀ := Nat.div_pos hst hs
  have hr₀_lt : r₀ < s := Nat.mod_lt t (by omega)
  have ht_decomp : s * d₀ + r₀ = t := Nat.div_add_mod t s
  have ht_lt_2sd : t < 2 * s * d₀ := by
    have : s * d₀ ≥ s := Nat.le_mul_of_pos_right s hd₀_pos
    nlinarith
  have hclose' : s' * d₀ ≤ t - t' := hclose
  have hs'd_le_t : s' * d₀ ≤ t := hclose'.trans (Nat.sub_le t t')
  have ht'_le : t' ≤ t - s' * d₀ := by omega
  constructor
  · by_cases hhalf : 2 * s' ≤ s
    · exact Or.inl hhalf
    · right
      have h2s' : s + 1 ≤ 2 * s' := by omega
      have h4 : 4 * (s' * d₀) = 2 * (2 * s') * d₀ := by ring
      have hge : 2 * (s + 1) * d₀ ≤ 4 * (s' * d₀) := by
        rw [h4]
        exact Nat.mul_le_mul_right d₀ (Nat.mul_le_mul_left 2 h2s')
      have hgt : t < 2 * (s + 1) * d₀ := by
        have : s * d₀ ≥ s := Nat.le_mul_of_pos_right s hd₀_pos
        nlinarith
      omega
  · have hprod_le : 2 * (s' * t') ≤ 2 * s' * (t - s' * d₀) := by
      calc
        2 * (s' * t') = (2 * s') * t' := by ring
        _ ≤ (2 * s') * (t - s' * d₀) := Nat.mul_le_mul_left (2 * s') ht'_le
    -- Cast to `ℤ` so polynomial factoring applies without natural-subtraction caveats.
    have hZ : (2 : ℤ) * (s' : ℤ) * ((t : ℤ) - (s' : ℤ) * (d₀ : ℤ)) < (s : ℤ) * (t : ℤ) := by
      by_cases hhalf : 2 * s' ≤ s
      · rcases Nat.eq_zero_or_pos s' with rfl | hs'_pos
        · have hsZ : (0 : ℤ) < (s : ℤ) := by omega
          have htZ : (0 : ℤ) < (t : ℤ) := by omega
          have : (0 : ℤ) < (s : ℤ) * (t : ℤ) := mul_pos hsZ htZ
          simpa using this
        · have hs'Z : (0 : ℤ) < (s' : ℤ) := by exact_mod_cast hs'_pos
          have hd₀Z : (0 : ℤ) < (d₀ : ℤ) := by exact_mod_cast hd₀_pos
          have h1 : (0 : ℤ) ≤ ((s : ℤ) - 2 * (s' : ℤ)) * (t : ℤ) :=
            mul_nonneg (by omega) (by positivity)
          have h2 : (0 : ℤ) < 2 * ((s' : ℤ) ^ 2) * (d₀ : ℤ) := by positivity
          nlinarith
      · have htZ : (t : ℤ) < 2 * (s : ℤ) * (d₀ : ℤ) := by exact_mod_cast ht_lt_2sd
        have h1 : (1 : ℤ) ≤ 2 * (s : ℤ) * (d₀ : ℤ) - (t : ℤ) := by omega
        have h2 : (1 : ℤ) ≤ 2 * (s' : ℤ) - (s : ℤ) := by omega
        have h3 : (1 : ℤ) ≤ (2 * (s : ℤ) * (d₀ : ℤ) - (t : ℤ)) * (2 * (s' : ℤ) - (s : ℤ)) :=
          one_le_mul_of_one_le_of_one_le h1 h2
        have h4 : (0 : ℤ) ≤ 2 * ((s : ℤ) - (s' : ℤ)) ^ 2 * (d₀ : ℤ) := by positivity
        have hid : (s : ℤ) * (t : ℤ) - 2 * (s' : ℤ) * ((t : ℤ) - (s' : ℤ) * (d₀ : ℤ)) =
            (2 * (s : ℤ) * (d₀ : ℤ) - (t : ℤ)) * (2 * (s' : ℤ) - (s : ℤ)) +
            2 * ((s : ℤ) - (s' : ℤ)) ^ 2 * (d₀ : ℤ) := by ring
        linarith
    have hNat : 2 * s' * (t - s' * d₀) < s * t := by
      have hZ' : (((2 * s' * (t - s' * d₀) : ℕ) : ℤ)) < (((s * t : ℕ) : ℤ)) := by
        push_cast [hs'd_le_t]
        exact hZ
      exact_mod_cast hZ'
    exact lt_of_le_of_lt hprod_le hNat

/-- Every active non-doubling step strictly halves the product `a * b` of active side sizes, while
every step (doubling or not) keeps `a * b` nonincreasing. -/
lemma validTitleStep_product_bounds
    {st st' : TitlePairingState} (hstep : ValidTitleStep st st') :
    st'.a * st'.b ≤ st.a * st.b ∧
    (st.isMixed → ¬ st.isDoublingRound → 2 * (st'.a * st'.b) < st.a * st.b) := by
  rcases hstep with ⟨ha, hb, hrest⟩
  refine ⟨Nat.mul_le_mul ha hb, ?_⟩
  rintro ⟨ha1, hb1⟩ hnd
  have hnot0 : ¬ (st.a = 0 ∨ st.b = 0) := by omega
  simp only [hnot0, ↓reduceIte] at hrest
  unfold TitlePairingState.isDoublingRound at hnd
  by_cases hab : st.a ≤ st.b
  · simp only [hab, ↓reduceIte] at hrest hnd
    have hdeg_ne : pairingDegree st.qA st.a st.b ≠ st.qA := fun h => hnd ⟨ha1, hb1, h⟩
    have hdeg_eq : pairingDegree st.qA st.a st.b = st.b / st.a := by
      unfold pairingDegree at hdeg_ne ⊢
      rcases min_cases st.qA (st.b / st.a) with ⟨hEq, _⟩ | ⟨hEq, _⟩
      · exact False.elim (hdeg_ne hEq)
      · exact hEq
    have hclose : st'.a * (st.b / st.a) ≤ st.b - st'.b := by
      simpa [hdeg_eq] using hrest.2.2
    exact (nonDoubling_side_reduction ha1 hab ha hb hclose).2
  · simp only [hab, ↓reduceIte] at hrest hnd
    have hba : st.b ≤ st.a := by omega
    have hdeg_ne : pairingDegree st.qB st.b st.a ≠ st.qB := fun h => hnd ⟨ha1, hb1, h⟩
    have hdeg_eq : pairingDegree st.qB st.b st.a = st.a / st.b := by
      unfold pairingDegree at hdeg_ne ⊢
      rcases min_cases st.qB (st.a / st.b) with ⟨hEq, _⟩ | ⟨hEq, _⟩
      · exact False.elim (hdeg_ne hEq)
      · exact hEq
    have hclose : st'.b * (st.a / st.b) ≤ st.a - st'.a := by
      simpa [hdeg_eq] using hrest.2.2
    have hlt := (nonDoubling_side_reduction hb1 hba hb ha hclose).2
    simpa [mul_comm] using hlt

/-- **Round-count termination bound for mixed titles** (Section B.3, lines 1655–1658):
Any mixed title with initial side sizes `a₀ ≤ k` and `b₀ ≤ k` (`k ≥ 1`) and initial quotas
`qA = qB = 1` can undergo at most `4 * Nat.clog 2 (2 * k) + 2` active mixed rounds before one
side becomes empty. -/
theorem mixed_title_rounds_le
    {k T : ℕ} (hk : 1 ≤ k)
    (tr : Fin (T + 1) → TitlePairingState)
    (ha₀ : (tr 0).a ≤ k) (hb₀ : (tr 0).b ≤ k)
    (hqA₀ : (tr 0).qA = 1) (hqB₀ : (tr 0).qB = 1)
    (hsteps : ∀ r : Fin T, ValidTitleStep (tr r.castSucc) (tr r.succ))
    (hmixed : ∀ r : Fin T, (tr r.castSucc).isMixed) :
    T ≤ 4 * Nat.clog 2 (2 * k) + 2 := by
  classical
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · omega
  · let L : ℕ := Nat.clog 2 (2 * k)
    have h2k_le : 2 * k ≤ 2 ^ L := Nat.le_pow_clog one_lt_two (2 * k)
    have ha_le : ∀ j : Fin (T + 1), (tr j).a ≤ k := by
      intro j
      induction j using Fin.induction with
      | zero => exact ha₀
      | succ r ih => exact (hsteps r).1.trans ih
    have hb_le : ∀ j : Fin (T + 1), (tr j).b ≤ k := by
      intro j
      induction j using Fin.induction with
      | zero => exact hb₀
      | succ r ih => exact (hsteps r).2.1.trans ih
    -- Count Side-A doublings, Side-B doublings, and non-doubling rounds up to step `j`.
    let dA : Fin (T + 1) → ℕ := fun j =>
      (Finset.univ.filter (fun r : Fin T => r.val < j.val ∧ (tr r.castSucc).doublesA)).card
    let dB : Fin (T + 1) → ℕ := fun j =>
      (Finset.univ.filter (fun r : Fin T => r.val < j.val ∧ (tr r.castSucc).doublesB)).card
    let nD : Fin (T + 1) → ℕ := fun j =>
      (Finset.univ.filter (fun r : Fin T => r.val < j.val ∧ ¬ (tr r.castSucc).isDoublingRound)).card
    have hfilt_zero : ∀ (P : Fin T → Prop) [DecidablePred P],
        (Finset.univ.filter (fun r : Fin T => r.val < (0 : Fin (T + 1)).val ∧ P r)).card = 0 := by
      intro P _
      rw [Finset.card_eq_zero]
      ext r
      simp
    have hfilt_succ : ∀ (P : Fin T → Prop) [DecidablePred P] (r : Fin T),
        (Finset.univ.filter (fun s : Fin T => s.val < r.succ.val ∧ P s)).card =
          (Finset.univ.filter (fun s : Fin T => s.val < r.castSucc.val ∧ P s)).card +
          (if P r then 1 else 0) := by
      intro P _ r
      by_cases hPr : P r
      · have hEq : Finset.univ.filter (fun s : Fin T => s.val < r.succ.val ∧ P s) =
            insert r (Finset.univ.filter (fun s : Fin T => s.val < r.castSucc.val ∧ P s)) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.val_succ, Fin.val_castSucc]
          constructor
          · rintro ⟨hlt, hPs⟩
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with hEq_val | hlt'
            · exact Or.inl (Fin.ext hEq_val)
            · exact Or.inr ⟨hlt', hPs⟩
          · rintro (rfl | ⟨hlt', hPs⟩)
            · exact ⟨Nat.lt_succ_self _, hPr⟩
            · exact ⟨Nat.lt_succ_of_lt hlt', hPs⟩
        have hnotMem : r ∉ Finset.univ.filter (fun s : Fin T => s.val < r.castSucc.val ∧ P s) := by
          simp
        rw [hEq, Finset.card_insert_of_notMem hnotMem]
        simp only [hPr, ↓reduceIte]
      · have hEq : Finset.univ.filter (fun s : Fin T => s.val < r.succ.val ∧ P s) =
            Finset.univ.filter (fun s : Fin T => s.val < r.castSucc.val ∧ P s) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castSucc]
          constructor
          · rintro ⟨hlt, hPs⟩
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with hEq_val | hlt'
            · have hs_eq : s = r := Fin.ext hEq_val
              subst hs_eq; exact False.elim (hPr hPs)
            · exact ⟨hlt', hPs⟩
          · rintro ⟨hlt', hPs⟩
            exact ⟨Nat.lt_succ_of_lt hlt', hPs⟩
        simp only [hPr, ↓reduceIte, Nat.add_zero]
        exact congrArg Finset.card hEq
    have hqA_inv : ∀ j : Fin (T + 1),
        (tr j).qA = 2 ^ dA j ∧ (tr j).qA ≤ 2 * k := by
      intro j
      induction j using Fin.induction with
      | zero =>
        have hd0 : dA 0 = 0 := hfilt_zero (fun r => (tr r.castSucc).doublesA)
        rw [hqA₀, hd0, pow_zero]
        exact ⟨rfl, by omega⟩
      | succ r ih =>
        rcases ih with ⟨hq_eq, hq_le⟩
        have hd_step := hfilt_succ (fun s => (tr s.castSucc).doublesA) r
        change dA r.succ = dA r.castSucc + _ at hd_step
        have hst := hsteps r
        rcases hmixed r with ⟨ha1, hb1⟩
        have hnot0 : ¬ ((tr r.castSucc).a = 0 ∨ (tr r.castSucc).b = 0) := by omega
        rcases hst with ⟨_, _, hrest⟩
        simp only [hnot0, ↓reduceIte] at hrest
        by_cases hab : (tr r.castSucc).a ≤ (tr r.castSucc).b
        · simp only [hab, ↓reduceIte] at hrest
          by_cases hdbl : pairingDegree (tr r.castSucc).qA (tr r.castSucc).a (tr r.castSucc).b =
              (tr r.castSucc).qA
          · have hda : (tr r.castSucc).doublesA := ⟨ha1, hb1, hab, hdbl⟩
            have hq_next : (tr r.succ).qA = 2 * (tr r.castSucc).qA := by
              rw [hrest.1]; unfold nextQuota; simp [hdbl]
            have hq_le_k : (tr r.castSucc).qA ≤ k := by
              calc
                (tr r.castSucc).qA
                  = pairingDegree (tr r.castSucc).qA (tr r.castSucc).a (tr r.castSucc).b := hdbl.symm
                _ ≤ (tr r.castSucc).b / (tr r.castSucc).a := pairingDegree_le_div _ _ _
                _ ≤ (tr r.castSucc).b := Nat.div_le_self _ _
                _ ≤ k := hb_le r.castSucc
            rw [hd_step]
            simp only [hda, ↓reduceIte]
            rw [pow_succ', hq_next, hq_eq]
            exact ⟨rfl, by omega⟩
          · have hnda : ¬ (tr r.castSucc).doublesA := fun h => hdbl h.2.2.2
            have hq_next : (tr r.succ).qA = (tr r.castSucc).qA := by
              rw [hrest.1]; unfold nextQuota; simp [hdbl]
            rw [hd_step]
            simp only [hnda, ↓reduceIte, Nat.add_zero, hq_next]
            exact ⟨hq_eq, hq_le⟩
        · simp only [hab, ↓reduceIte] at hrest
          have hnda : ¬ (tr r.castSucc).doublesA := fun h => hab h.2.2.1
          rw [hd_step]
          simp only [hnda, ↓reduceIte, Nat.add_zero, hrest.1]
          exact ⟨hq_eq, hq_le⟩
    have hqB_inv : ∀ j : Fin (T + 1),
        (tr j).qB = 2 ^ dB j ∧ (tr j).qB ≤ 2 * k := by
      intro j
      induction j using Fin.induction with
      | zero =>
        have hd0 : dB 0 = 0 := hfilt_zero (fun r => (tr r.castSucc).doublesB)
        rw [hqB₀, hd0, pow_zero]
        exact ⟨rfl, by omega⟩
      | succ r ih =>
        rcases ih with ⟨hq_eq, hq_le⟩
        have hd_step := hfilt_succ (fun s => (tr s.castSucc).doublesB) r
        change dB r.succ = dB r.castSucc + _ at hd_step
        have hst := hsteps r
        rcases hmixed r with ⟨ha1, hb1⟩
        have hnot0 : ¬ ((tr r.castSucc).a = 0 ∨ (tr r.castSucc).b = 0) := by omega
        rcases hst with ⟨_, _, hrest⟩
        simp only [hnot0, ↓reduceIte] at hrest
        by_cases hab : (tr r.castSucc).a ≤ (tr r.castSucc).b
        · simp only [hab, ↓reduceIte] at hrest
          have hndb : ¬ (tr r.castSucc).doublesB := by
            unfold TitlePairingState.doublesB; omega
          rw [hd_step]
          simp only [hndb, ↓reduceIte, Nat.add_zero, hrest.2.1]
          exact ⟨hq_eq, hq_le⟩
        · simp only [hab, ↓reduceIte] at hrest
          have hba_lt : (tr r.castSucc).b < (tr r.castSucc).a := by omega
          by_cases hdbl : pairingDegree (tr r.castSucc).qB (tr r.castSucc).b (tr r.castSucc).a =
              (tr r.castSucc).qB
          · have hdb : (tr r.castSucc).doublesB := ⟨ha1, hb1, hba_lt, hdbl⟩
            have hq_next : (tr r.succ).qB = 2 * (tr r.castSucc).qB := by
              rw [hrest.2.1]; unfold nextQuota; simp [hdbl]
            have hq_le_k : (tr r.castSucc).qB ≤ k := by
              calc
                (tr r.castSucc).qB
                  = pairingDegree (tr r.castSucc).qB (tr r.castSucc).b (tr r.castSucc).a := hdbl.symm
                _ ≤ (tr r.castSucc).a / (tr r.castSucc).b := pairingDegree_le_div _ _ _
                _ ≤ (tr r.castSucc).a := Nat.div_le_self _ _
                _ ≤ k := ha_le r.castSucc
            rw [hd_step]
            simp only [hdb, ↓reduceIte]
            rw [pow_succ', hq_next, hq_eq]
            exact ⟨rfl, by omega⟩
          · have hndb : ¬ (tr r.castSucc).doublesB := fun h => hdbl h.2.2.2
            have hq_next : (tr r.succ).qB = (tr r.castSucc).qB := by
              rw [hrest.2.1]; unfold nextQuota; simp [hdbl]
            rw [hd_step]
            simp only [hndb, ↓reduceIte, Nat.add_zero, hq_next]
            exact ⟨hq_eq, hq_le⟩
    have hprod_inv : ∀ j : Fin (T + 1),
        2 ^ nD j * ((tr j).a * (tr j).b) ≤ (tr 0).a * (tr 0).b := by
      intro j
      induction j using Fin.induction with
      | zero =>
        have hn0 : nD 0 = 0 := hfilt_zero (fun r => ¬ (tr r.castSucc).isDoublingRound)
        simp [hn0]
      | succ r ih =>
        have hn_step := hfilt_succ (fun s => ¬ (tr s.castSucc).isDoublingRound) r
        change nD r.succ = nD r.castSucc + _ at hn_step
        obtain ⟨hmono, hhalf⟩ := validTitleStep_product_bounds (hsteps r)
        by_cases hdbl : (tr r.castSucc).isDoublingRound
        · rw [hn_step]
          simp only [hdbl, not_true_eq_false, ↓reduceIte, Nat.add_zero]
          exact (Nat.mul_le_mul_left _ hmono).trans ih
        · rw [hn_step]
          simp only [hdbl, not_false_eq_true, ↓reduceIte]
          rw [pow_succ]
          have h2 : 2 * ((tr r.succ).a * (tr r.succ).b) ≤ (tr r.castSucc).a * (tr r.castSucc).b :=
            le_of_lt (hhalf (hmixed r) hdbl)
          calc
            2 ^ nD r.castSucc * 2 * ((tr r.succ).a * (tr r.succ).b)
              = 2 ^ nD r.castSucc * (2 * ((tr r.succ).a * (tr r.succ).b)) := by ring
            _ ≤ 2 ^ nD r.castSucc * ((tr r.castSucc).a * (tr r.castSucc).b) :=
                Nat.mul_le_mul_left _ h2
            _ ≤ (tr 0).a * (tr 0).b := ih
    let topIdx : Fin (T + 1) := ⟨T, Nat.lt_succ_self T⟩
    let prevIdx : Fin T := ⟨T - 1, by omega⟩
    have hdA_le : dA topIdx ≤ L := by
      rcases hqA_inv topIdx with ⟨hq_eq, hq_le⟩
      have hpow : 2 ^ dA topIdx ≤ 2 ^ L := by linarith
      exact (Nat.pow_le_pow_iff_right one_lt_two).mp hpow
    have hdB_le : dB topIdx ≤ L := by
      rcases hqB_inv topIdx with ⟨hq_eq, hq_le⟩
      have hpow : 2 ^ dB topIdx ≤ 2 ^ L := by linarith
      exact (Nat.pow_le_pow_iff_right one_lt_two).mp hpow
    have hnD_prev_le : nD prevIdx.castSucc ≤ 2 * L := by
      rcases hmixed prevIdx with ⟨ha1, hb1⟩
      have hprod_pos : 1 ≤ (tr prevIdx.castSucc).a * (tr prevIdx.castSucc).b :=
        Nat.mul_pos ha1 hb1
      have h1 := hprod_inv prevIdx.castSucc
      have hpow : 2 ^ nD prevIdx.castSucc ≤ 2 ^ (2 * L) := by
        calc
          2 ^ nD prevIdx.castSucc
            ≤ 2 ^ nD prevIdx.castSucc * ((tr prevIdx.castSucc).a * (tr prevIdx.castSucc).b) :=
              Nat.le_mul_of_pos_right _ hprod_pos
          _ ≤ (tr 0).a * (tr 0).b := h1
          _ ≤ k * k := Nat.mul_le_mul ha₀ hb₀
          _ ≤ (2 * k) * (2 * k) := by nlinarith
          _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul h2k_le h2k_le
          _ = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
      exact (Nat.pow_le_pow_iff_right one_lt_two).mp hpow
    have hnD_top_le : nD topIdx ≤ 2 * L + 1 := by
      have htop_eq : topIdx = prevIdx.succ := Fin.ext (by simp [topIdx, prevIdx]; omega)
      rw [htop_eq]
      have hn_step := hfilt_succ (fun s => ¬ (tr s.castSucc).isDoublingRound) prevIdx
      change nD prevIdx.succ = nD prevIdx.castSucc + _ at hn_step
      rw [hn_step]
      split_ifs <;> omega
    have hpart : ∀ j : Fin (T + 1), j.val ≤ dA j + dB j + nD j := by
      intro j
      induction j using Fin.induction with
      | zero => simp
      | succ r ih =>
        simp only [Fin.val_castSucc] at ih
        have h1 := hfilt_succ (fun s => (tr s.castSucc).doublesA) r
        have h2 := hfilt_succ (fun s => (tr s.castSucc).doublesB) r
        have h3 := hfilt_succ (fun s => ¬ (tr s.castSucc).isDoublingRound) r
        change dA r.succ = dA r.castSucc + _ at h1
        change dB r.succ = dB r.castSucc + _ at h2
        change nD r.succ = nD r.castSucc + _ at h3
        rw [h1, h2, h3, Fin.val_succ]
        by_cases hdbl : (tr r.castSucc).isDoublingRound
        · rcases ((tr r.castSucc).isDoublingRound_iff).mp hdbl with hda | hdb
          · simp only [hda, ↓reduceIte]; split_ifs <;> omega
          · simp only [hdb, ↓reduceIte]; split_ifs <;> omega
        · simp only [hdbl, not_false_eq_true, ↓reduceIte]; split_ifs <;> omega
    have hT_bound : T ≤ dA topIdx + dB topIdx + nD topIdx := hpart topIdx
    omega

/-- Potential function `Φ(a, b, qA, qB) = a (qA - 1) + b (qB - 1)` representing previously banked
doubling closures held by the currently active readers (Section B.3, lines 1653–1655). -/
def triplePotential (st : TitlePairingState) : ℕ :=
  st.a * (st.qA - 1) + st.b * (st.qB - 1)

/-- Single-step potential inequality: in every valid round at a title,
`roundTriples + Φ' ≤ 2 * ((a - a') + (b - b')) + Φ`, corresponding to the fact that each closed
incidence pays at most twice (Section B.3, lines 1652–1655). -/
lemma validTitleStep_triples_add_potential_le
    {st st' : TitlePairingState}
    (hqA : 1 ≤ st.qA) (hqB : 1 ≤ st.qB)
    (hstep : ValidTitleStep st st') :
    1 ≤ st'.qA ∧ 1 ≤ st'.qB ∧
    st.roundTriples + triplePotential st' ≤
      2 * ((st.a - st'.a) + (st.b - st'.b)) + triplePotential st := by
  rcases hstep with ⟨ha, hb, hrest⟩
  unfold TitlePairingState.roundTriples triplePotential
  by_cases h0 : st.a = 0 ∨ st.b = 0
  · simp only [h0, ↓reduceIte, zero_add] at hrest ⊢
    rw [hrest.1, hrest.2]
    refine ⟨hqA, hqB, ?_⟩
    have h1 : st'.a * (st.qA - 1) ≤ st.a * (st.qA - 1) := Nat.mul_le_mul_right _ ha
    have h2 : st'.b * (st.qB - 1) ≤ st.b * (st.qB - 1) := Nat.mul_le_mul_right _ hb
    omega
  · simp only [h0, ↓reduceIte] at hrest ⊢
    by_cases hab : st.a ≤ st.b
    · simp only [hab, ↓reduceIte] at hrest ⊢
      rcases hrest with ⟨hqA', hqB', hclose⟩
      rw [hqB']
      have hb_pot : st'.b * (st.qB - 1) ≤ st.b * (st.qB - 1) := Nat.mul_le_mul_right _ hb
      let d := pairingDegree st.qA st.a st.b
      have hd_le_q : d ≤ st.qA := pairingDegree_le_quota st.qA st.a st.b
      by_cases hdbl : d = st.qA
      · have hqA_eq : st'.qA = 2 * st.qA := by
          rw [hqA']; unfold nextQuota; simp [d, hdbl]
        rw [hqA_eq]
        refine ⟨by omega, hqB, ?_⟩
        change st.a * d + (st'.a * (2 * st.qA - 1) + st'.b * (st.qB - 1)) ≤ _
        rw [hdbl]
        have hclose' : st'.a * st.qA ≤ st.b - st'.b := by simpa [d, hdbl] using hclose
        -- Cast to `ℤ` for clean linear arithmetic.
        have hZ : ((st.a * st.qA + (st'.a * (2 * st.qA - 1) + st'.b * (st.qB - 1)) : ℕ) : ℤ) ≤
            (((2 * ((st.a - st'.a) + (st.b - st'.b)) +
              (st.a * (st.qA - 1) + st.b * (st.qB - 1))) : ℕ) : ℤ) := by
          have h2q : 1 ≤ 2 * st.qA := by omega
          push_cast [hqA, hqB, h2q, ha, hb]
          have hclZ : (st'.a : ℤ) * (st.qA : ℤ) ≤ (st.b : ℤ) - (st'.b : ℤ) := by
            have : ((st'.a * st.qA : ℕ) : ℤ) ≤ ((st.b - st'.b : ℕ) : ℤ) := by
              exact_mod_cast hclose'
            push_cast [hb] at this
            exact this
          have hbpZ : (st'.b : ℤ) * ((st.qB : ℤ) - 1) ≤ (st.b : ℤ) * ((st.qB : ℤ) - 1) := by
            nlinarith
          nlinarith
        exact_mod_cast hZ
      · have hqA_eq : st'.qA = st.qA := by
          rw [hqA']; unfold nextQuota; simp [d, hdbl]
        rw [hqA_eq]
        refine ⟨hqA, hqB, ?_⟩
        change st.a * d + (st'.a * (st.qA - 1) + st'.b * (st.qB - 1)) ≤ _
        have hd_le_q1 : d ≤ st.qA - 1 := by omega
        have hclose' : st'.a * d ≤ st.b - st'.b := hclose
        have hZ : ((st.a * d + (st'.a * (st.qA - 1) + st'.b * (st.qB - 1)) : ℕ) : ℤ) ≤
            (((2 * ((st.a - st'.a) + (st.b - st'.b)) +
              (st.a * (st.qA - 1) + st.b * (st.qB - 1))) : ℕ) : ℤ) := by
          push_cast [hqA, hqB, ha, hb]
          have hclZ : (st'.a : ℤ) * (d : ℤ) ≤ (st.b : ℤ) - (st'.b : ℤ) := by
            have : ((st'.a * d : ℕ) : ℤ) ≤ ((st.b - st'.b : ℕ) : ℤ) := by
              exact_mod_cast hclose'
            push_cast [hb] at this
            exact this
          have hdZ : (d : ℤ) ≤ (st.qA : ℤ) - 1 := by
            have : ((d : ℕ) : ℤ) ≤ ((st.qA - 1 : ℕ) : ℤ) := by exact_mod_cast hd_le_q1
            push_cast [hqA] at this
            exact this
          have hmul1 : ((st.a : ℤ) - (st'.a : ℤ)) * (d : ℤ) ≤
              ((st.a : ℤ) - (st'.a : ℤ)) * ((st.qA : ℤ) - 1) :=
            mul_le_mul_of_nonneg_left hdZ (by omega)
          nlinarith
        exact_mod_cast hZ
    · simp only [hab, ↓reduceIte] at hrest ⊢
      rcases hrest with ⟨hqA', hqB', hclose⟩
      rw [hqA']
      let d := pairingDegree st.qB st.b st.a
      have hd_le_q : d ≤ st.qB := pairingDegree_le_quota st.qB st.b st.a
      by_cases hdbl : d = st.qB
      · have hqB_eq : st'.qB = 2 * st.qB := by
          rw [hqB']; unfold nextQuota; simp [d, hdbl]
        rw [hqB_eq]
        refine ⟨hqA, by omega, ?_⟩
        change st.b * d + (st'.a * (st.qA - 1) + st'.b * (2 * st.qB - 1)) ≤ _
        rw [hdbl]
        have hclose' : st'.b * st.qB ≤ st.a - st'.a := by simpa [d, hdbl] using hclose
        have hZ : ((st.b * st.qB + (st'.a * (st.qA - 1) + st'.b * (2 * st.qB - 1)) : ℕ) : ℤ) ≤
            (((2 * ((st.a - st'.a) + (st.b - st'.b)) +
              (st.a * (st.qA - 1) + st.b * (st.qB - 1))) : ℕ) : ℤ) := by
          have h2q : 1 ≤ 2 * st.qB := by omega
          push_cast [hqA, hqB, h2q, ha, hb]
          have hclZ : (st'.b : ℤ) * (st.qB : ℤ) ≤ (st.a : ℤ) - (st'.a : ℤ) := by
            have : ((st'.b * st.qB : ℕ) : ℤ) ≤ ((st.a - st'.a : ℕ) : ℤ) := by
              exact_mod_cast hclose'
            push_cast [ha] at this
            exact this
          nlinarith
        exact_mod_cast hZ
      · have hqB_eq : st'.qB = st.qB := by
          rw [hqB']; unfold nextQuota; simp [d, hdbl]
        rw [hqB_eq]
        refine ⟨hqA, hqB, ?_⟩
        change st.b * d + (st'.a * (st.qA - 1) + st'.b * (st.qB - 1)) ≤ _
        have hd_le_q1 : d ≤ st.qB - 1 := by omega
        have hclose' : st'.b * d ≤ st.a - st'.a := hclose
        have hZ : ((st.b * d + (st'.a * (st.qA - 1) + st'.b * (st.qB - 1)) : ℕ) : ℤ) ≤
            (((2 * ((st.a - st'.a) + (st.b - st'.b)) +
              (st.a * (st.qA - 1) + st.b * (st.qB - 1))) : ℕ) : ℤ) := by
          push_cast [hqA, hqB, ha, hb]
          have hclZ : (st'.b : ℤ) * (d : ℤ) ≤ (st.a : ℤ) - (st'.a : ℤ) := by
            have : ((st'.b * d : ℕ) : ℤ) ≤ ((st.a - st'.a : ℕ) : ℤ) := by
              exact_mod_cast hclose'
            push_cast [ha] at this
            exact this
          have hdZ : (d : ℤ) ≤ (st.qB : ℤ) - 1 := by
            have : ((d : ℕ) : ℤ) ≤ ((st.qB - 1 : ℕ) : ℤ) := by exact_mod_cast hd_le_q1
            push_cast [hqB] at this
            exact this
          have hmul1 : ((st.b : ℤ) - (st'.b : ℤ)) * (d : ℤ) ≤
              ((st.b : ℤ) - (st'.b : ℤ)) * ((st.qB : ℤ) - 1) :=
            mul_le_mul_of_nonneg_left hdZ (by omega)
          nlinarith
        exact_mod_cast hZ

/-- **Amortized triple-charging bound at a single title** (Section B.3, lines 1651–1655):
Starting with quotas `qA = qB = 1`, the total number of triples generated across any `T` valid
rounds at a title is at most `2 * e_cl`, where `e_cl = (a₀ - a_T) + (b₀ - b_T)` is the number of
closed incidences at that title. -/
theorem title_triples_le_two_mul_closed
    {T : ℕ} (tr : Fin (T + 1) → TitlePairingState)
    (hqA₀ : (tr 0).qA = 1) (hqB₀ : (tr 0).qB = 1)
    (hsteps : ∀ r : Fin T, ValidTitleStep (tr r.castSucc) (tr r.succ)) :
    let e_cl := ((tr 0).a - (tr ⟨T, Nat.lt_succ_self T⟩).a) +
                ((tr 0).b - (tr ⟨T, Nat.lt_succ_self T⟩).b)
    ∑ r : Fin T, (tr r.castSucc).roundTriples ≤ 2 * e_cl := by
  intro e_cl
  have hinv : ∀ (d : ℕ) (hd : d ≤ T),
      1 ≤ (tr ⟨d, Nat.lt_succ_of_le hd⟩).qA ∧
      1 ≤ (tr ⟨d, Nat.lt_succ_of_le hd⟩).qB ∧
      (tr ⟨d, Nat.lt_succ_of_le hd⟩).a ≤ (tr 0).a ∧
      (tr ⟨d, Nat.lt_succ_of_le hd⟩).b ≤ (tr 0).b ∧
      (∑ r ∈ Finset.univ.filter (fun r : Fin T => r.val < d), (tr r.castSucc).roundTriples) +
        triplePotential (tr ⟨d, Nat.lt_succ_of_le hd⟩) ≤
        2 * (((tr 0).a - (tr ⟨d, Nat.lt_succ_of_le hd⟩).a) +
             ((tr 0).b - (tr ⟨d, Nat.lt_succ_of_le hd⟩).b)) := by
    intro d hd
    induction d with
    | zero =>
      have h0_eq : (⟨0, Nat.lt_succ_of_le hd⟩ : Fin (T + 1)) = 0 := rfl
      rw [h0_eq]
      have hfilt : Finset.univ.filter (fun r : Fin T => r.val < 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro r _; simp
      rw [hfilt, Finset.sum_empty]
      unfold triplePotential
      rw [hqA₀, hqB₀]
      omega
    | succ d ih =>
      have hd_lt : d < T := Nat.lt_of_succ_le hd
      obtain ⟨hqA_d, hqB_d, ha_d, hb_d, hpot_d⟩ := ih (Nat.le_of_lt hd_lt)
      let r : Fin T := ⟨d, hd_lt⟩
      have hrcast : r.castSucc = ⟨d, Nat.lt_succ_of_le (Nat.le_of_lt hd_lt)⟩ := Fin.ext rfl
      have hrsucc : r.succ = ⟨d + 1, Nat.lt_succ_of_le hd⟩ := Fin.ext rfl
      obtain ⟨hqA', hqB', hstep_pot⟩ :=
        validTitleStep_triples_add_potential_le
          (by simpa [hrcast] using hqA_d) (by simpa [hrcast] using hqB_d) (hsteps r)
      have ha_step : (tr r.succ).a ≤ (tr r.castSucc).a := (hsteps r).1
      have hb_step : (tr r.succ).b ≤ (tr r.castSucc).b := (hsteps r).2.1
      rw [hrsucc] at hqA' hqB' hstep_pot ha_step hb_step
      rw [hrcast] at hstep_pot ha_step hb_step
      have hfilt : Finset.univ.filter (fun s : Fin T => s.val < d + 1) =
          insert r (Finset.univ.filter (fun s : Fin T => s.val < d)) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hlt
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with hEq | hlt'
          · exact Or.inl (Fin.ext hEq)
          · exact Or.inr hlt'
        · rintro (rfl | hlt')
          · exact Nat.lt_succ_self d
          · exact Nat.lt_succ_of_lt hlt'
      have hnotMem : r ∉ Finset.univ.filter (fun s : Fin T => s.val < d) := by
        simp [r]
      rw [hfilt, Finset.sum_insert hnotMem]
      rw [hrcast]
      refine ⟨hqA', hqB', ha_step.trans ha_d, hb_step.trans hb_d, ?_⟩
      omega
  obtain ⟨_, _, _, _, hfinal⟩ := hinv T le_rfl
  have huniv : Finset.univ.filter (fun r : Fin T => r.val < T) = Finset.univ := by
    ext r; simp
  rw [huniv] at hfinal
  dsimp [e_cl]
  omega

/-- **Global amortized triple-charging bound across all titles** (Section B.3, lines 1651–1655 &
1677): summing over all titles `l : Title`, the total triples generated across all `T` rounds is
at most `2 * E_cl`, where `E_cl` is the total number of closed incidences across all titles. -/
theorem all_titles_triples_le_two_mul_closed
    {Title : Type*} [Fintype Title] {T : ℕ}
    (tr : Title → Fin (T + 1) → TitlePairingState)
    (hqA₀ : ∀ l : Title, (tr l 0).qA = 1)
    (hqB₀ : ∀ l : Title, (tr l 0).qB = 1)
    (hsteps : ∀ (l : Title) (r : Fin T), ValidTitleStep (tr l r.castSucc) (tr l r.succ)) :
    ∑ l : Title, ∑ r : Fin T, (tr l r.castSucc).roundTriples ≤
      2 * ∑ l : Title, (((tr l 0).a - (tr l ⟨T, Nat.lt_succ_self T⟩).a) +
                        ((tr l 0).b - (tr l ⟨T, Nat.lt_succ_self T⟩).b)) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ =>
    title_triples_le_two_mul_closed (tr l) (hqA₀ l) (hqB₀ l) (hsteps l)

end QuotaDoublingPairing

/-! ## Section B.4 (`sec:B.4`, pp. 32–35): Grid Separating Statistic, Option Pricing, and Child Plan -/

section GridSeparatingStatistic

/-- Equally spaced grid value `g / G ∈ [0, 1]` for `g : Fin G` (`G ≥ 1`). -/
noncomputable def gridCoord (G : ℕ) (g : Fin G) : ℝ :=
  (g.val : ℝ) / (G : ℝ)

lemma gridCoord_mem_Icc {G : ℕ} (g : Fin G) :
    gridCoord G g ∈ Set.Icc (0 : ℝ) 1 := by
  unfold gridCoord
  have hG : (0 : ℝ) < (G : ℝ) := by
    have : 0 < G := lt_of_le_of_lt (Nat.zero_le g.val) g.isLt
    exact_mod_cast this
  refine ⟨div_nonneg (Nat.cast_nonneg _) hG.le, (div_le_one hG).mpr ?_⟩
  exact_mod_cast le_of_lt g.isLt

/-- Grid-weighted average statistic `Q_α(x) = (1 / m₀) ∑_{l < m₀} (α_l / G) I_l(x)`
(Section B.4, lines 1740–1742). -/
noncomputable def gridStatistic (G : ℕ) {m₀ : ℕ} {U : Type*}
    (pref : Fin m₀ → U → ℝ) (α : Fin m₀ → Fin G) (x : U) : ℝ :=
  (1 / (m₀ : ℝ)) * ∑ l : Fin m₀, gridCoord G (α l) * pref l x

/-- Induced normalized mean `(1 / m₀) ∑_{l < m₀} (α_l / G) μ_{c, l}` of `gridStatistic` for class
or buyer `c`. -/
noncomputable def gridStatisticMean (G : ℕ) {m₀ : ℕ} {Class : Type*}
    (μ_pref : Class → Fin m₀ → ℝ) (α : Fin m₀ → Fin G) (c : Class) : ℝ :=
  (1 / (m₀ : ℝ)) * ∑ l : Fin m₀, gridCoord G (α l) * μ_pref c l

lemma gridStatistic_mem_Icc {G m₀ : ℕ} (hm₀ : 1 ≤ m₀) {U : Type*}
    (pref : Fin m₀ → U → ℝ)
    (hpref : ∀ (l : Fin m₀) (x : U), pref l x ∈ Set.Icc (0 : ℝ) 1)
    (α : Fin m₀ → Fin G) (x : U) :
    gridStatistic G pref α x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold gridStatistic
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => ?_), ?_⟩
  · exact mul_nonneg (gridCoord_mem_Icc (α l)).1 (hpref l x).1
  · have hsum_le : (∑ l : Fin m₀, gridCoord G (α l) * pref l x) ≤ (m₀ : ℝ) := by
      calc
        ∑ l : Fin m₀, gridCoord G (α l) * pref l x
          ≤ ∑ _l : Fin m₀, (1 : ℝ) := by
            refine Finset.sum_le_sum fun l _ => ?_
            rcases gridCoord_mem_Icc (α l) with ⟨hg0, hg1⟩
            rcases hpref l x with ⟨hp0, hp1⟩
            nlinarith
        _ = (m₀ : ℝ) := by simp
    rw [one_div, inv_mul_le_iff₀ hm₀_pos, mul_one]
    exact hsum_le

/-- Linearity of normalized physical means for `gridStatistic`: if each prefix indicator `pref l`
is integrable on `S` and `μ_pref c l = (∫_S pref l dν) / ν.real S`, then the normalized physical
mean `(∫_S Q_α dν) / ν.real S` equals `gridStatisticMean G μ_pref α c`. -/
lemma integral_gridStatistic_div_eq_mean
    {α_sp Class : Type*} [MeasurableSpace α_sp] (ν : Measure α_sp) (S : Set α_sp)
    {G m₀ : ℕ} (pref : Fin m₀ → α_sp → ℝ)
    (hint : ∀ l : Fin m₀, IntegrableOn (pref l) S ν)
    (μ_pref : Class → Fin m₀ → ℝ)
    (α : Fin m₀ → Fin G) (c : Class)
    (hmean : ∀ l : Fin m₀, μ_pref c l = (∫ x in S, pref l x ∂ν) / ν.real S) :
    (∫ x in S, gridStatistic G pref α x ∂ν) / ν.real S =
      gridStatisticMean G μ_pref α c := by
  unfold gridStatistic gridStatisticMean
  rw [integral_const_mul,
    setIntegral_finset_sum ν S Finset.univ _ (fun l _ => (hint l).const_mul (gridCoord G (α l)))]
  rw [mul_div_assoc, Finset.sum_div]
  refine congrArg ((1 / (m₀ : ℝ)) * ·) (Finset.sum_congr rfl fun l _ => ?_)
  rw [integral_const_mul, mul_div_assoc, hmean l]

/-- Finset of bad grid coefficient tuples `α : Fin m₀ → Fin G` for which classes `c₁, c₂` have
`Q_α`-mean difference strictly less than `d`. -/
noncomputable def badGridTuples (G : ℕ) {m₀ : ℕ} {Class : Type*}
    (μ_pref : Class → Fin m₀ → ℝ) (d : ℝ) (c₁ c₂ : Class) :
    Finset (Fin m₀ → Fin G) :=
  open Classical in
  Finset.univ.filter (fun α =>
    |gridStatisticMean G μ_pref α c₁ - gridStatisticMean G μ_pref α c₂| < d)

/-- **Pairwise bad-grid-tuple fraction bound** (Section B.4, lines 1742–1745):
With grid size `G = P₀ ^ 6` (`P₀ ≥ 1`), `m₀ ≥ 1`, `η > 0`, and `d ≥ 0`, if classes `c₁, c₂` differ
by at least `η / P₀^{a₀}` on some prefix `l₀ : Fin m₀`, then the fraction of grid tuples giving an
average difference strictly below `d` satisfies
`|badGridTuples| / G^{m₀} ≤ 2 * m₀ * d * P₀^{a₀} / η + 2 / P₀^6`. -/
theorem badGridTuples_fraction_le
    {P₀ a₀ m₀ : ℕ} (hP₀ : 1 ≤ P₀) (hm₀ : 1 ≤ m₀)
    {Class : Type*} (μ_pref : Class → Fin m₀ → ℝ)
    {η d : ℝ} (hη : 0 < η) (hd : 0 ≤ d)
    {c₁ c₂ : Class} {l₀ : Fin m₀}
    (hsep : η / ((P₀ : ℝ) ^ a₀) ≤ |μ_pref c₁ l₀ - μ_pref c₂ l₀|) :
    let G := P₀ ^ 6
    ((badGridTuples G μ_pref d c₁ c₂).card : ℝ) / ((G : ℝ) ^ m₀) ≤
      2 * (m₀ : ℝ) * d * ((P₀ : ℝ) ^ a₀) / η + 2 / ((P₀ : ℝ) ^ 6) := by
  classical
  intro G
  have hG_pos_nat : 0 < G := pow_pos (by omega) 6
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG_pos_nat
  have hP_pos : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast hP₀
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀
  let Rest := {l : Fin m₀ // l ≠ l₀}
  let eFib : (Rest → Fin G) × Fin G ≃ (Fin m₀ → Fin G) :=
    { toFun := fun p l => if h : l = l₀ then p.2 else p.1 ⟨l, h⟩
      invFun := fun α => (fun r => α r.1, α l₀)
      left_inv := fun ⟨β, g⟩ => by
        ext r
        · simp [r.2]
        · simp
      right_inv := fun α => by
        ext l
        by_cases h : l = l₀
        · subst h; simp
        · simp [h] }
  let W : ℝ := (2 * (m₀ : ℝ) * d * ((P₀ : ℝ) ^ a₀) / η) * (G : ℝ)
  have hW_nn : 0 ≤ W := by positivity
  let slice : (Rest → Fin G) → Finset (Fin G) := fun β =>
    Finset.univ.filter (fun g : Fin G => eFib (β, g) ∈ badGridTuples G μ_pref d c₁ c₂)
  have hslice_le : ∀ β : Rest → Fin G, ((slice β).card : ℝ) ≤ W + 1 := by
    intro β
    by_cases hne : (slice β).Nonempty
    · let gmin : Fin G := (slice β).min' hne
      let gmax : Fin G := (slice β).max' hne
      have hgmin_mem : gmin ∈ slice β := Finset.min'_mem (slice β) hne
      have hgmax_mem : gmax ∈ slice β := Finset.max'_mem (slice β) hne
      have hbad_min : |gridStatisticMean G μ_pref (eFib (β, gmin)) c₁ -
          gridStatisticMean G μ_pref (eFib (β, gmin)) c₂| < d := by
        simpa [slice, badGridTuples] using hgmin_mem
      have hbad_max : |gridStatisticMean G μ_pref (eFib (β, gmax)) c₁ -
          gridStatisticMean G μ_pref (eFib (β, gmax)) c₂| < d := by
        simpa [slice, badGridTuples] using hgmax_mem
      let B : ℝ := (μ_pref c₁ l₀ - μ_pref c₂ l₀) / (m₀ : ℝ)
      have hB_ge : η / ((m₀ : ℝ) * ((P₀ : ℝ) ^ a₀)) ≤ |B| := by
        dsimp [B]
        rw [abs_div, abs_of_pos hm₀_pos]
        calc
          η / ((m₀ : ℝ) * ((P₀ : ℝ) ^ a₀)) = (η / ((P₀ : ℝ) ^ a₀)) / (m₀ : ℝ) := by
            rw [div_div, mul_comm]
          _ ≤ |μ_pref c₁ l₀ - μ_pref c₂ l₀| / (m₀ : ℝ) :=
            div_le_div_of_nonneg_right hsep hm₀_pos.le
      have hB_pos : 0 < |B| := lt_of_lt_of_le (by positivity) hB_ge
      have hdiff_eq : ∀ g₁ g₂ : Fin G,
          (gridStatisticMean G μ_pref (eFib (β, g₂)) c₁ -
            gridStatisticMean G μ_pref (eFib (β, g₂)) c₂) -
          (gridStatisticMean G μ_pref (eFib (β, g₁)) c₁ -
            gridStatisticMean G μ_pref (eFib (β, g₁)) c₂) =
          (gridCoord G g₂ - gridCoord G g₁) * B := by
        intro g₁ g₂
        unfold gridStatisticMean
        simp only [← mul_sub, ← Finset.sum_sub_distrib, ← sub_mul]
        have hsum : (∑ l : Fin m₀,
            (gridCoord G (eFib (β, g₂) l) - gridCoord G (eFib (β, g₁) l)) *
              (μ_pref c₁ l - μ_pref c₂ l)) =
            (gridCoord G g₂ - gridCoord G g₁) * (μ_pref c₁ l₀ - μ_pref c₂ l₀) := by
          rw [Finset.sum_eq_single l₀]
          · simp [eFib]
          · intro l _ hne_l
            simp [eFib, hne_l]
          · intro hl₀; exact False.elim (hl₀ (Finset.mem_univ l₀))
        rw [hsum]
        dsimp [B]
        ring
      have hspan_lt : |((gridCoord G gmax - gridCoord G gmin) * B)| < 2 * d := by
        rw [← hdiff_eq gmin gmax]
        calc
          |(gridStatisticMean G μ_pref (eFib (β, gmax)) c₁ -
              gridStatisticMean G μ_pref (eFib (β, gmax)) c₂) -
            (gridStatisticMean G μ_pref (eFib (β, gmin)) c₁ -
              gridStatisticMean G μ_pref (eFib (β, gmin)) c₂)|
            ≤ |gridStatisticMean G μ_pref (eFib (β, gmax)) c₁ -
                gridStatisticMean G μ_pref (eFib (β, gmax)) c₂| +
              |gridStatisticMean G μ_pref (eFib (β, gmin)) c₁ -
                gridStatisticMean G μ_pref (eFib (β, gmin)) c₂| := abs_sub _ _
          _ < d + d := add_lt_add hbad_max hbad_min
          _ = 2 * d := by ring
      have hgmin_le_gmax : gmin.val ≤ gmax.val :=
        Fin.le_iff_val_le_val.mp (Finset.min'_le (slice β) gmax hgmax_mem)
      have hcoord_nn : 0 ≤ gridCoord G gmax - gridCoord G gmin := by
        unfold gridCoord
        have : (gmin.val : ℝ) ≤ (gmax.val : ℝ) := by exact_mod_cast hgmin_le_gmax
        exact sub_nonneg.mpr (div_le_div_of_nonneg_right this hG_pos.le)
      rw [abs_mul, abs_of_nonneg hcoord_nn] at hspan_lt
      have hval_diff_le : ((gmax.val - gmin.val : ℕ) : ℝ) ≤ W := by
        have hcast : ((gmax.val - gmin.val : ℕ) : ℝ) = (gmax.val : ℝ) - (gmin.val : ℝ) :=
          Nat.cast_sub hgmin_le_gmax
        have hcoord_eq : gridCoord G gmax - gridCoord G gmin =
            ((gmax.val - gmin.val : ℕ) : ℝ) / (G : ℝ) := by
          unfold gridCoord
          rw [hcast, sub_div]
        rw [hcoord_eq] at hspan_lt
        have h1 : ((gmax.val - gmin.val : ℕ) : ℝ) ≤ (2 * d / |B|) * (G : ℝ) := by
          have hdiv : ((gmax.val - gmin.val : ℕ) : ℝ) / (G : ℝ) ≤ 2 * d / |B| :=
            (le_div_iff₀ hB_pos).mpr hspan_lt.le
          exact (div_le_iff₀ hG_pos).mp hdiv
        have h2 : 2 * d / |B| ≤ 2 * (m₀ : ℝ) * d * ((P₀ : ℝ) ^ a₀) / η := by
          calc
            2 * d / |B| ≤ 2 * d / (η / ((m₀ : ℝ) * ((P₀ : ℝ) ^ a₀))) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hB_ge
            _ = 2 * (m₀ : ℝ) * d * ((P₀ : ℝ) ^ a₀) / η := by
              rw [div_div_eq_mul_div]; ring
        calc
          ((gmax.val - gmin.val : ℕ) : ℝ) ≤ (2 * d / |B|) * (G : ℝ) := h1
          _ ≤ (2 * (m₀ : ℝ) * d * ((P₀ : ℝ) ^ a₀) / η) * (G : ℝ) :=
            mul_le_mul_of_nonneg_right h2 hG_pos.le
      let box : Finset (Fin G) :=
        Finset.univ.filter (fun g : Fin G => gmin.val ≤ g.val ∧ g.val ≤ gmax.val)
      have hsub_box : slice β ⊆ box := by
        intro g hg
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ g,
          Fin.le_iff_val_le_val.mp (Finset.min'_le (slice β) g hg),
          Fin.le_iff_val_le_val.mp (Finset.le_max' (slice β) g hg)⟩
      have hbox_card : box.card ≤ gmax.val - gmin.val + 1 := by
        let toRange : Fin G → ℕ := fun g => g.val - gmin.val
        have hinj : Set.InjOn toRange (box : Set (Fin G)) := by
          intro g₁ hg₁ g₂ hg₂ hEq
          have h1 := (Finset.mem_filter.mp hg₁).2.1
          have h2 := (Finset.mem_filter.mp hg₂).2.1
          exact Fin.ext (by dsimp [toRange] at hEq; omega)
        have himg : box.image toRange ⊆ Finset.range (gmax.val - gmin.val + 1) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨g, hg, rfl⟩
          have h2 := (Finset.mem_filter.mp hg).2.2
          rw [Finset.mem_range]
          dsimp [toRange]
          omega
        calc
          box.card = (box.image toRange).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (gmax.val - gmin.val + 1)).card := Finset.card_le_card himg
          _ = gmax.val - gmin.val + 1 := Finset.card_range _
      have hcard_nat : (slice β).card ≤ gmax.val - gmin.val + 1 :=
        (Finset.card_le_card hsub_box).trans hbox_card
      have hcard_real : ((slice β).card : ℝ) ≤ ((gmax.val - gmin.val : ℕ) : ℝ) + 1 := by
        exact_mod_cast hcard_nat
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      simp only [Finset.card_empty, Nat.cast_zero]
      linarith
  have hbad_card_eq : (badGridTuples G μ_pref d c₁ c₂).card =
      ∑ β : Rest → Fin G, (slice β).card := by
    let preBad : Finset ((Rest → Fin G) × Fin G) :=
      Finset.univ.filter (fun p => eFib p ∈ badGridTuples G μ_pref d c₁ c₂)
    have hmap : preBad.map eFib.toEmbedding = badGridTuples G μ_pref d c₁ c₂ := by
      ext α
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, preBad, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨by rintro ⟨p, hp, rfl⟩; exact hp, fun hα => ⟨eFib.symm α, by simpa using hα, by simp⟩⟩
    rw [← hmap, Finset.card_map]
    have hprod : preBad = Finset.univ.biUnion (fun β : Rest → Fin G =>
        (slice β).image (fun g => (β, g))) := by
      ext ⟨β, g⟩
      simp [preBad, slice]
    rw [hprod, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun β _ => ?_
      exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro β₁ _ β₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨g₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨g₂, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  have hRest_card : Fintype.card (Rest → Fin G) * G = G ^ m₀ := by
    have h1 : Fintype.card ((Rest → Fin G) × Fin G) = Fintype.card (Fin m₀ → Fin G) :=
      Fintype.card_congr eFib
    simpa [Fintype.card_prod] using h1
  have hRest_real : (Fintype.card (Rest → Fin G) : ℝ) * (G : ℝ) = (G : ℝ) ^ m₀ := by
    exact_mod_cast hRest_card
  have hGm_pos : (0 : ℝ) < (G : ℝ) ^ m₀ := pow_pos hG_pos m₀
  have htotal_le : ((badGridTuples G μ_pref d c₁ c₂).card : ℝ) ≤
      (Fintype.card (Rest → Fin G) : ℝ) * (W + 1) := by
    rw [hbad_card_eq, Nat.cast_sum]
    calc
      ∑ β : Rest → Fin G, ((slice β).card : ℝ)
        ≤ ∑ _β : Rest → Fin G, (W + 1) := Finset.sum_le_sum fun β _ => hslice_le β
      _ = (Fintype.card (Rest → Fin G) : ℝ) * (W + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hG_cast : (G : ℝ) = (P₀ : ℝ) ^ 6 := by dsimp [G]; push_cast; rfl
  calc
    ((badGridTuples G μ_pref d c₁ c₂).card : ℝ) / ((G : ℝ) ^ m₀)
      ≤ ((Fintype.card (Rest → Fin G) : ℝ) * (W + 1)) / ((G : ℝ) ^ m₀) :=
        div_le_div_of_nonneg_right htotal_le hGm_pos.le
    _ = (W + 1) / (G : ℝ) := by
        rw [← hRest_real, mul_div_mul_left _ _ (by
          have hpos : 0 < Fintype.card (Rest → Fin G) := by
            have : 0 < G ^ m₀ := pow_pos hG_pos_nat m₀
            rw [← hRest_card] at this
            exact Nat.pos_of_mul_pos_right this
          exact_mod_cast hpos.ne')]
    _ = 2 * (m₀ : ℝ) * d * ((P₀ : ℝ) ^ a₀) / η + 1 / ((P₀ : ℝ) ^ 6) := by
        rw [add_div, ← hG_cast]
        dsimp [W]
        rw [mul_div_cancel_right₀ _ hG_pos.ne']
    _ ≤ 2 * (m₀ : ℝ) * d * ((P₀ : ℝ) ^ a₀) / η + 2 / ((P₀ : ℝ) ^ 6) := by
        have : 1 / ((P₀ : ℝ) ^ 6) ≤ 2 / ((P₀ : ℝ) ^ 6) :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith

/-- **Existence of the grid-enumerated separating statistic `Q`** (Section B.4, lines 1740–1748):
Given `1 ≤ m₀ ≤ k - 1` recorded separating prefixes on `U`, `r ≤ k` classes, `P₀ = L₀ * (k + 2)`
with `L₀ ≥ 1` (e.g. `L₀ ≥ 10`), `G = P₀ ^ 6`, and `d = η / P₀^{a₀ + 7}` (`η > 0`), if every pair of
distinct classes differs by at least `η / P₀^{a₀}` on at least one prefix, then:
1. Summing the pairwise bad-tuple fraction bound over all `< k²` unordered class pairs gives
   strictly `< 1`.
2. Hence there exists a grid tuple `α : Fin m₀ → Fin G` whose statistic `Q = gridStatistic G pref α`
   maps `U → [0, 1]` and separates every pair of distinct classes by at least `d`. -/
theorem exists_grid_separating_statistic
    {k r m₀ L₀ a₀ : ℕ}
    (hm₀_pos : 1 ≤ m₀) (hm₀_le : m₀ ≤ k - 1)
    (hr_le : r ≤ k) (hL₀ : 1 ≤ L₀)
    {U : Type*} (pref : Fin m₀ → U → ℝ)
    (hpref : ∀ (l : Fin m₀) (x : U), pref l x ∈ Set.Icc (0 : ℝ) 1)
    (μ_pref : Fin r → Fin m₀ → ℝ)
    {η : ℝ} (hη : 0 < η)
    (hsep : ∀ c₁ c₂ : Fin r, c₁ ≠ c₂ →
      ∃ l₀ : Fin m₀, η / (((L₀ * (k + 2) : ℕ) : ℝ) ^ a₀) ≤ |μ_pref c₁ l₀ - μ_pref c₂ l₀|) :
    let P₀ := L₀ * (k + 2)
    let G := P₀ ^ 6
    let d := η / ((P₀ : ℝ) ^ (a₀ + 7))
    let pairs := Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2)
    (pairs.card < k ^ 2) ∧
    ((pairs.card : ℝ) * (2 * (m₀ : ℝ) * d * ((P₀ : ℝ) ^ a₀) / η + 2 / ((P₀ : ℝ) ^ 6)) < 1) ∧
    ∃ α : Fin m₀ → Fin G,
      (∀ x : U, gridStatistic G pref α x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ c₁ c₂ : Fin r, c₁ ≠ c₂ →
        d ≤ |gridStatisticMean G μ_pref α c₁ - gridStatisticMean G μ_pref α c₂|) := by
  classical
  intro P₀ G d pairs
  have hk_ge2 : 2 ≤ k := by omega
  have hP₀_ge4 : 4 ≤ P₀ := by
    calc
      4 = 1 * 4 := by norm_num
      _ ≤ L₀ * (k + 2) := Nat.mul_le_mul hL₀ (by omega)
  have hP₀_pos : 1 ≤ P₀ := by omega
  have hpairs_lt : pairs.card < k ^ 2 := by
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have hp0 : pairs.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _; exact False.elim (Fin.elim0 p.1)
      rw [hp0]
      positivity
    · let diag0 : Fin r × Fin r := (⟨0, hr_pos⟩, ⟨0, hr_pos⟩)
      have hnot : diag0 ∉ pairs := by simp [pairs, diag0]
      have hlt_univ : pairs.card < (Finset.univ : Finset (Fin r × Fin r)).card :=
        Finset.card_lt_card ⟨Finset.subset_univ pairs, fun h => hnot (h (Finset.mem_univ diag0))⟩
      calc
        pairs.card < (Finset.univ : Finset (Fin r × Fin r)).card := hlt_univ
        _ = r * r := by simp
        _ ≤ k * k := Nat.mul_le_mul hr_le hr_le
        _ = k ^ 2 := by ring
  have hd_nn : 0 ≤ d := by dsimp [d]; positivity
  have hP_real_ge4 : (4 : ℝ) ≤ (P₀ : ℝ) := by exact_mod_cast hP₀_ge4
  have hP_real_pos : (0 : ℝ) < (P₀ : ℝ) := by linarith
  have hm₀_lt_P : (m₀ : ℝ) ≤ (P₀ : ℝ) := by
    have : m₀ ≤ P₀ := by
      have : k + 2 ≤ L₀ * (k + 2) := Nat.le_mul_of_pos_left (k + 2) hL₀
      omega
    exact_mod_cast this
  have hterm_le : 2 * (m₀ : ℝ) * d * ((P₀ : ℝ) ^ a₀) / η + 2 / ((P₀ : ℝ) ^ 6) ≤
      4 / ((P₀ : ℝ) ^ 6) := by
    have hfirst : 2 * (m₀ : ℝ) * d * ((P₀ : ℝ) ^ a₀) / η =
        2 * (m₀ : ℝ) / ((P₀ : ℝ) ^ 7) := by
      dsimp [d]
      rw [pow_add]
      have hη_ne : η ≠ 0 := hη.ne'
      have hPa_ne : ((P₀ : ℝ) ^ a₀) ≠ 0 := pow_ne_zero a₀ hP_real_pos.ne'
      field_simp
    rw [hfirst]
    have h1 : 2 * (m₀ : ℝ) / ((P₀ : ℝ) ^ 7) ≤ 2 / ((P₀ : ℝ) ^ 6) := by
      have h7 : (P₀ : ℝ) ^ 7 = (P₀ : ℝ) * ((P₀ : ℝ) ^ 6) := by ring
      have hP6 : (0 : ℝ) < (P₀ : ℝ) ^ 6 := pow_pos hP_real_pos 6
      rw [h7, div_le_div_iff₀ (mul_pos hP_real_pos hP6) hP6]
      nlinarith
    calc
      2 * (m₀ : ℝ) / ((P₀ : ℝ) ^ 7) + 2 / ((P₀ : ℝ) ^ 6)
        ≤ 2 / ((P₀ : ℝ) ^ 6) + 2 / ((P₀ : ℝ) ^ 6) := add_le_add h1 le_rfl
      _ = 4 / ((P₀ : ℝ) ^ 6) := by ring
  have hk_lt_P : (k : ℝ) ^ 2 ≤ (P₀ : ℝ) ^ 2 := by
    have hkP : k ≤ P₀ := by
      have : k + 2 ≤ L₀ * (k + 2) := Nat.le_mul_of_pos_left (k + 2) hL₀
      omega
    have hkP_real : (k : ℝ) ≤ (P₀ : ℝ) := by exact_mod_cast hkP
    nlinarith
  have hunion_lt : (pairs.card : ℝ) *
      (2 * (m₀ : ℝ) * d * ((P₀ : ℝ) ^ a₀) / η + 2 / ((P₀ : ℝ) ^ 6)) < 1 := by
    have hp_real : (pairs.card : ℝ) ≤ (k : ℝ) ^ 2 := by
      exact_mod_cast (le_of_lt hpairs_lt)
    calc
      (pairs.card : ℝ) * (2 * (m₀ : ℝ) * d * ((P₀ : ℝ) ^ a₀) / η + 2 / ((P₀ : ℝ) ^ 6))
        ≤ ((k : ℝ) ^ 2) * (4 / ((P₀ : ℝ) ^ 6)) :=
          mul_le_mul hp_real hterm_le (by positivity) (by positivity)
      _ ≤ ((P₀ : ℝ) ^ 2) * (4 / ((P₀ : ℝ) ^ 6)) :=
          mul_le_mul_of_nonneg_right hk_lt_P (by positivity)
      _ = 4 / ((P₀ : ℝ) ^ 4) := by
          have h6 : (P₀ : ℝ) ^ 6 = ((P₀ : ℝ) ^ 2) * ((P₀ : ℝ) ^ 4) := by ring
          rw [h6]
          have hP2_ne : ((P₀ : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hP_real_pos.ne'
          field_simp
      _ < 1 := by
          rw [div_lt_one (by positivity)]
          have : (4 : ℝ) ^ 4 ≤ (P₀ : ℝ) ^ 4 := by gcongr
          linarith [show (4 : ℝ) < (4 : ℝ) ^ 4 by norm_num]
  let allBad : Finset (Fin m₀ → Fin G) :=
    pairs.biUnion (fun p => badGridTuples G μ_pref d p.1 p.2)
  have hGm_pos : (0 : ℝ) < ((G : ℝ) ^ m₀) := by
    have : 0 < G := pow_pos (by omega) 6
    have hG_real : (0 : ℝ) < (G : ℝ) := by exact_mod_cast this
    exact pow_pos hG_real m₀
  have hallBad_lt : (allBad.card : ℝ) < (G : ℝ) ^ m₀ := by
    have hbi : (allBad.card : ℝ) ≤
        ∑ p ∈ pairs, ((badGridTuples G μ_pref d p.1 p.2).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hpair_each : ∀ p ∈ pairs,
        ((badGridTuples G μ_pref d p.1 p.2).card : ℝ) ≤
          (2 * (m₀ : ℝ) * d * ((P₀ : ℝ) ^ a₀) / η + 2 / ((P₀ : ℝ) ^ 6)) * ((G : ℝ) ^ m₀) := by
      intro p hp
      have hne_p : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.ne
      obtain ⟨l₀, hl₀⟩ := hsep p.1 p.2 hne_p
      exact (div_le_iff₀ hGm_pos).mp (badGridTuples_fraction_le hP₀_pos hm₀_pos μ_pref hη hd_nn hl₀)
    calc
      (allBad.card : ℝ)
        ≤ ∑ p ∈ pairs, ((badGridTuples G μ_pref d p.1 p.2).card : ℝ) := hbi
      _ ≤ ∑ _p ∈ pairs,
            (2 * (m₀ : ℝ) * d * ((P₀ : ℝ) ^ a₀) / η + 2 / ((P₀ : ℝ) ^ 6)) * ((G : ℝ) ^ m₀) :=
          Finset.sum_le_sum hpair_each
      _ = ((pairs.card : ℝ) *
            (2 * (m₀ : ℝ) * d * ((P₀ : ℝ) ^ a₀) / η + 2 / ((P₀ : ℝ) ^ 6))) * ((G : ℝ) ^ m₀) := by
          simp [mul_assoc]
      _ < 1 * ((G : ℝ) ^ m₀) := mul_lt_mul_of_pos_right hunion_lt hGm_pos
      _ = (G : ℝ) ^ m₀ := one_mul _
  have hallBad_lt_univ : allBad.card < (Finset.univ : Finset (Fin m₀ → Fin G)).card := by
    have huniv_card : ((Finset.univ : Finset (Fin m₀ → Fin G)).card : ℝ) = (G : ℝ) ^ m₀ := by
      simp
    rw [← huniv_card] at hallBad_lt
    exact_mod_cast hallBad_lt
  have hex_good : (Finset.univ \ allBad).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    have := Finset.card_le_card hempty
    omega
  obtain ⟨α, hα_mem⟩ := hex_good
  have hα_not_bad : α ∉ allBad := (Finset.mem_sdiff.mp hα_mem).2
  refine ⟨hpairs_lt, hunion_lt, α, fun x => gridStatistic_mem_Icc hm₀_pos pref hpref α x, ?_⟩
  intro c₁ c₂ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hp_mem : (c₁, c₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hnot : α ∉ badGridTuples G μ_pref d c₁ c₂ :=
      fun h => hα_not_bad (Finset.mem_biUnion.mpr ⟨(c₁, c₂), hp_mem, h⟩)
    simp only [badGridTuples, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact hnot
  · have hp_mem : (c₂, c₁) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
    have hnot : α ∉ badGridTuples G μ_pref d c₂ c₁ :=
      fun h => hα_not_bad (Finset.mem_biUnion.mpr ⟨(c₂, c₁), hp_mem, h⟩)
    simp only [badGridTuples, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    rwa [abs_sub_comm]

/-- **Central subgap extraction among all `p` positive buyers** (Section B.4, lines 1749–1752):
Given `p ≤ k` positive buyers with `Q`-means `q : PosBuyer → ℝ` and `r ≥ 2` (in particular for
`r ≥ 4` or `r ≥ k^{0.95} / 2`) distinct representatives `rep : Fin r ↪ PosBuyer` pairwise
separated by at least `d > 0`, there exist a sorted ordering `σ : Fin p ≃ PosBuyer` and a
consecutive index `i` (`i + 1 < p`) such that:
1. The consecutive gap has width `q (σ (i + 1)) - q (σ i) ≥ d / (k + 1)`.
2. At least `r / 2` (and hence at least `r / 4`) positive buyers lie on the lower side `{≤ i}`, and
   at least `r - r / 2 ≥ r / 2 ≥ r / 4` positive buyers lie on the upper side `{≥ i + 1}`. -/
theorem exists_central_subgap_among_buyers
    {PosBuyer : Type*} [Fintype PosBuyer]
    {k r : ℕ} (hr : 2 ≤ r) (hp_le : Fintype.card PosBuyer ≤ k)
    (q : PosBuyer → ℝ) (rep : Fin r ↪ PosBuyer)
    {d : ℝ} (hd_pos : 0 < d)
    (hsep : ∀ c₁ c₂ : Fin r, c₁ ≠ c₂ → d ≤ |q (rep c₁) - q (rep c₂)|) :
    let p := Fintype.card PosBuyer
    ∃ (σ : Fin p ≃ PosBuyer) (i : ℕ) (hi : i + 1 < p),
      Monotone (q ∘ σ) ∧
      d / ((k : ℝ) + 1) ≤ q (σ ⟨i + 1, hi⟩) - q (σ ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
      r / 2 ≤ i + 1 ∧
      r / 4 ≤ i + 1 ∧
      r / 2 ≤ p - (i + 1) ∧
      r / 4 ≤ p - (i + 1) := by
  intro p
  have hr_le_p : r ≤ p := by
    simpa using Fintype.card_le_of_injective rep rep.injective
  let eB : PosBuyer ≃ Fin p := Fintype.equivFin PosBuyer
  let σ : Fin p ≃ PosBuyer := (Tuple.sort (q ∘ eB.symm)).trans eB.symm
  have hmono_σ : Monotone (q ∘ σ) := Tuple.monotone_sort (q ∘ eB.symm)
  let τ : Equiv.Perm (Fin r) := Tuple.sort (q ∘ rep)
  have hmono_τ : Monotone ((q ∘ rep) ∘ τ) := Tuple.monotone_sort (q ∘ rep)
  let j₀ : Fin r := ⟨r / 2 - 1, by omega⟩
  let j₁ : Fin r := ⟨r / 2, by omega⟩
  have hj₀_ne_j₁ : τ j₀ ≠ τ j₁ := fun h => by
    have := congrArg Fin.val (τ.injective h)
    dsimp [j₀, j₁] at this
    omega
  have hord_j : q (rep (τ j₀)) ≤ q (rep (τ j₁)) :=
    hmono_τ (Fin.le_iff_val_le_val.mpr (by dsimp [j₀, j₁]; omega))
  have hgap_rep : d ≤ q (rep (τ j₁)) - q (rep (τ j₀)) := by
    have h1 := hsep (τ j₁) (τ j₀) hj₀_ne_j₁.symm
    rwa [abs_of_nonneg (sub_nonneg.mpr hord_j)] at h1
  let a : Fin p := σ.symm (rep (τ j₀))
  let b : Fin p := σ.symm (rep (τ j₁))
  have hqa : q (σ a) = q (rep (τ j₀)) := by simp [a]
  have hqb : q (σ b) = q (rep (τ j₁)) := by simp [b]
  have hab_lt : a.val < b.val := by
    by_contra hnot
    have hba : b ≤ a := Fin.le_iff_val_le_val.mpr (by omega)
    have hle : q (σ b) ≤ q (σ a) := hmono_σ hba
    linarith
  let span : ℕ := b.val - a.val
  have hspan_pos : 0 < span := by omega
  have hspan_le : (span : ℝ) ≤ (k : ℝ) + 1 := by
    have : span ≤ k + 1 := by have := b.isLt; omega
    exact_mod_cast this
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let F : ℕ → ℝ := fun j => if h : j < p then q (σ ⟨j, h⟩) else 0
  have htel : ∑ m ∈ Finset.range span, (F (a.val + m + 1) - F (a.val + m)) =
      q (σ b) - q (σ a) := by
    rw [sum_range_telescope F a.val span]
    have habs : a.val + span = b.val := by omega
    rw [habs]
    simp [F, a.isLt, b.isLt]
  have hex_m : ∃ m ∈ Finset.range span,
      d / ((k : ℝ) + 1) ≤ F (a.val + m + 1) - F (a.val + m) := by
    by_contra hnot
    push Not at hnot
    have hsum_lt : ∑ m ∈ Finset.range span, (F (a.val + m + 1) - F (a.val + m)) <
        ∑ _m ∈ Finset.range span, d / ((k : ℝ) + 1) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hspan_pos.ne') hnot
    rw [htel, hqa, hqb] at hsum_lt
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lt
    have hdk : (span : ℝ) * (d / ((k : ℝ) + 1)) ≤ d := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ hk1_pos).mpr (by nlinarith)
    linarith
  obtain ⟨m, hm_mem, hm_gap⟩ := hex_m
  rw [Finset.mem_range] at hm_mem
  let i : ℕ := a.val + m
  have hi : i + 1 < p := by have := b.isLt; omega
  have hi0 : i < p := Nat.lt_of_succ_lt hi
  have hgap : d / ((k : ℝ) + 1) ≤ q (σ ⟨i + 1, hi⟩) - q (σ ⟨i, hi0⟩) := by
    simpa [F, i, hi, hi0] using hm_gap
  have hgap_pos : 0 < q (σ ⟨i + 1, hi⟩) - q (σ ⟨i, hi0⟩) :=
    lt_of_lt_of_le (div_pos hd_pos hk1_pos) hgap
  -- Lower-side count: all `r / 2` representatives `τ ⟨s, _⟩` for `s < r / 2` map to indices `≤ i`.
  let lowReps : Finset (Fin p) :=
    (Finset.univ.filter (fun s : Fin r => s.val < r / 2)).image (fun s => σ.symm (rep (τ s)))
  have hlow_sub : lowReps ⊆ Finset.univ.filter (fun idx : Fin p => idx.val ≤ i) := by
    intro idx hidx
    rcases Finset.mem_image.mp hidx with ⟨s, hs, rfl⟩
    rw [Finset.mem_filter] at hs ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hs_le_j₀ : s ≤ j₀ := Fin.le_iff_val_le_val.mpr (by dsimp [j₀]; omega)
    have hqs : q (rep (τ s)) ≤ q (σ ⟨i, hi0⟩) := by
      calc
        q (rep (τ s)) ≤ q (rep (τ j₀)) := hmono_τ hs_le_j₀
        _ = q (σ a) := hqa.symm
        _ ≤ q (σ ⟨i, hi0⟩) := hmono_σ (Fin.le_iff_val_le_val.mpr (by dsimp [i]; omega))
    by_contra hgt
    have hge : (⟨i + 1, hi⟩ : Fin p) ≤ σ.symm (rep (τ s)) :=
      Fin.le_iff_val_le_val.mpr (by dsimp; omega)
    have hq_ge : q (σ ⟨i + 1, hi⟩) ≤ q (rep (τ s)) := by
      simpa using hmono_σ hge
    linarith
  have hlow_card : lowReps.card = r / 2 := by
    dsimp [lowReps]
    rw [Finset.card_image_of_injective _ (fun s₁ s₂ h => τ.injective (rep.injective (σ.symm.injective h)))]
    let embL : Fin (r / 2) ↪ Fin r :=
      ⟨fun s => ⟨s.val, by have := s.isLt; omega⟩,
       fun s₁ s₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hEq : Finset.univ.filter (fun s : Fin r => s.val < r / 2) = Finset.univ.map embL := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, embL]
      exact ⟨fun h => ⟨⟨s.val, h⟩, rfl⟩, by rintro ⟨t, rfl⟩; exact t.isLt⟩
    rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hlow_bound : r / 2 ≤ i + 1 := by
    have hbox_le : (Finset.univ.filter (fun idx : Fin p => idx.val ≤ i)).card ≤ i + 1 := by
      have himg : (Finset.univ.filter (fun idx : Fin p => idx.val ≤ i)).image Fin.val ⊆
          Finset.range (i + 1) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨idx, hidx, rfl⟩
        rw [Finset.mem_range]
        have := (Finset.mem_filter.mp hidx).2
        omega
      calc
        (Finset.univ.filter (fun idx : Fin p => idx.val ≤ i)).card
          = ((Finset.univ.filter (fun idx : Fin p => idx.val ≤ i)).image Fin.val).card :=
            (Finset.card_image_of_injective _ (fun _ _ h => Fin.ext h)).symm
        _ ≤ (Finset.range (i + 1)).card := Finset.card_le_card himg
        _ = i + 1 := Finset.card_range _
    calc
      r / 2 = lowReps.card := hlow_card.symm
      _ ≤ (Finset.univ.filter (fun idx : Fin p => idx.val ≤ i)).card := Finset.card_le_card hlow_sub
      _ ≤ i + 1 := hbox_le
  -- Upper-side count: all `r - r / 2` representatives `τ ⟨s, _⟩` for `r / 2 ≤ s` map to `≥ i + 1`.
  let highReps : Finset (Fin p) :=
    (Finset.univ.filter (fun s : Fin r => r / 2 ≤ s.val)).image (fun s => σ.symm (rep (τ s)))
  have hhigh_sub : highReps ⊆ Finset.univ.filter (fun idx : Fin p => i + 1 ≤ idx.val) := by
    intro idx hidx
    rcases Finset.mem_image.mp hidx with ⟨s, hs, rfl⟩
    rw [Finset.mem_filter] at hs ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hj₁_le_s : j₁ ≤ s := Fin.le_iff_val_le_val.mpr hs.2
    have hqs : q (σ ⟨i + 1, hi⟩) ≤ q (rep (τ s)) := by
      calc
        q (σ ⟨i + 1, hi⟩) ≤ q (σ b) :=
          hmono_σ (Fin.le_iff_val_le_val.mpr (by dsimp [i, span] at *; omega))
        _ = q (rep (τ j₁)) := hqb
        _ ≤ q (rep (τ s)) := hmono_τ hj₁_le_s
    by_contra hlt
    have hle : σ.symm (rep (τ s)) ≤ (⟨i, hi0⟩ : Fin p) :=
      Fin.le_iff_val_le_val.mpr (by dsimp; omega)
    have hq_le : q (rep (τ s)) ≤ q (σ ⟨i, hi0⟩) := by
      simpa using hmono_σ hle
    linarith
  have hhigh_card : highReps.card = r - r / 2 := by
    dsimp [highReps]
    rw [Finset.card_image_of_injective _ (fun s₁ s₂ h => τ.injective (rep.injective (σ.symm.injective h)))]
    let embH : Fin (r - r / 2) ↪ Fin r :=
      ⟨fun s => ⟨r / 2 + s.val, by have := s.isLt; omega⟩,
       fun s₁ s₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hEq : Finset.univ.filter (fun s : Fin r => r / 2 ≤ s.val) = Finset.univ.map embH := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, embH]
      constructor
      · intro hge
        refine ⟨⟨s.val - r / 2, by have := s.isLt; omega⟩, ?_⟩
        apply Fin.ext
        change r / 2 + (s.val - r / 2) = s.val
        omega
      · rintro ⟨t, rfl⟩
        change r / 2 ≤ r / 2 + t.val
        omega
    rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hhigh_bound : r / 2 ≤ p - (i + 1) := by
    have hbox_le : (Finset.univ.filter (fun idx : Fin p => i + 1 ≤ idx.val)).card ≤ p - (i + 1) := by
      let toShift : Fin p → ℕ := fun idx => idx.val - (i + 1)
      have hinj : Set.InjOn toShift
          ((Finset.univ.filter (fun idx : Fin p => i + 1 ≤ idx.val) : Finset (Fin p)) : Set (Fin p)) := by
        intro idx₁ h₁ idx₂ h₂ hEq
        have h1 := (Finset.mem_filter.mp h₁).2
        have h2 := (Finset.mem_filter.mp h₂).2
        exact Fin.ext (by dsimp [toShift] at hEq; omega)
      have himg : (Finset.univ.filter (fun idx : Fin p => i + 1 ≤ idx.val)).image toShift ⊆
          Finset.range (p - (i + 1)) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨idx, hidx, rfl⟩
        have h1 := (Finset.mem_filter.mp hidx).2
        rw [Finset.mem_range]
        dsimp [toShift]
        have := idx.isLt
        omega
      calc
        (Finset.univ.filter (fun idx : Fin p => i + 1 ≤ idx.val)).card
          = ((Finset.univ.filter (fun idx : Fin p => i + 1 ≤ idx.val)).image toShift).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (p - (i + 1))).card := Finset.card_le_card himg
        _ = p - (i + 1) := Finset.card_range _
    calc
      r / 2 ≤ r - r / 2 := by omega
      _ = highReps.card := hhigh_card.symm
      _ ≤ (Finset.univ.filter (fun idx : Fin p => i + 1 ≤ idx.val)).card :=
          Finset.card_le_card hhigh_sub
      _ ≤ p - (i + 1) := hbox_le
  exact ⟨σ, i, hi, hmono_σ, hgap, hlow_bound, by omega, hhigh_bound, by omega⟩

end GridSeparatingStatistic

/-! ### Median-Centered Option Families `X, Y`, Primary/Secondary Split, and Child Division
(Section B.4, lines 1754–1828) -/

section MedianOptionFamilies

/-- Row-loss bound when rematching to a higher-or-equal total score matching on `BipOpenGraph`
(Section A.1, lines 1123–1126 & Section B.4, lines 1690–1691, 1809):
if `M₀, M ∈ G.perfectMatchings` and `matchingScore A M₀ ≤ matchingScore A M`, then in any row `i`
buyer `i` loses at most the sum of other buyers' shortfalls under `M₀`. -/
lemma BipOpenGraph.rematch_row_loss_le
    {BuyerP TitleP : Type*} [Fintype BuyerP] [DecidableEq BuyerP]
    [Fintype TitleP] [DecidableEq TitleP]
    (G : BipOpenGraph BuyerP TitleP)
    (A : BuyerP → TitleP → ℝ) {M₀ M : BuyerP ≃ TitleP}
    (_hM₀ : M₀ ∈ G.perfectMatchings) (hM : M ∈ G.perfectMatchings)
    (hopt : BipOpenGraph.matchingScore A M₀ ≤ BipOpenGraph.matchingScore A M)
    (i : BuyerP) :
    A i (M₀ i) - A i (M i) ≤
      ∑ j ∈ (Finset.univ : Finset BuyerP).erase i, G.rowShortfall A M₀ j := by
  have hM_edges : ∀ j : BuyerP, (j, M j) ∈ G.edges := G.mem_perfectMatchings.mp hM
  have hsum_M₀ : BipOpenGraph.matchingScore A M₀ =
      (∑ j ∈ (Finset.univ : Finset BuyerP).erase i, A j (M₀ j)) + A i (M₀ i) := by
    unfold BipOpenGraph.matchingScore
    exact (Finset.sum_erase_add Finset.univ (fun j => A j (M₀ j)) (Finset.mem_univ i)).symm
  have hsum_M : BipOpenGraph.matchingScore A M =
      (∑ j ∈ (Finset.univ : Finset BuyerP).erase i, A j (M j)) + A i (M i) := by
    unfold BipOpenGraph.matchingScore
    exact (Finset.sum_erase_add Finset.univ (fun j => A j (M j)) (Finset.mem_univ i)).symm
  have hdiff : A i (M₀ i) - A i (M i) ≤
      ∑ j ∈ (Finset.univ : Finset BuyerP).erase i, (A j (M j) - A j (M₀ j)) := by
    rw [Finset.sum_sub_distrib]
    linarith
  exact hdiff.trans (Finset.sum_le_sum fun j _ => G.sub_le_rowShortfall A M₀ (hM_edges j))

/-- Minimum-zero supporting subtractive prices `price : Copy → ℝ` for an assignment
`M : Buyer ≃ Copy` on raw value table `V : Buyer → Copy → ℝ` (Section B.4, lines 1775–1776). -/
def IsMinZeroSupportingPrices {Buyer Copy : Type*}
    (V : Buyer → Copy → ℝ) (M : Buyer ≃ Copy) (price : Copy → ℝ) : Prop :=
  (∀ c : Copy, 0 ≤ price c) ∧
  (∃ c₀ : Copy, price c₀ = 0) ∧
  (∀ (i : Buyer) (c : Copy), V i c - price c ≤ V i (M i) - price (M i))

/-- Buyer `i`'s best net value `max_c (V_{i, c} - price_c) = V_{i, M(i)} - price_{M(i)}` under
supporting prices. -/
def netMaxVal {Buyer Copy : Type*}
    (V : Buyer → Copy → ℝ) (M : Buyer ≃ Copy) (price : Copy → ℝ) (i : Buyer) : ℝ :=
  V i (M i) - price (M i)

/-- Any assignment `M : Buyer ≃ Copy` admitting supporting subtractive prices maximizes total
assignment weight `∑_i V_{i, M'(i)}` over all bijections `M' : Buyer ≃ Copy`. -/
lemma IsMinZeroSupportingPrices.max_weight_assignment
    {Buyer Copy : Type*} [Fintype Buyer] [Fintype Copy]
    {V : Buyer → Copy → ℝ} {M : Buyer ≃ Copy} {price : Copy → ℝ}
    (hsupp : IsMinZeroSupportingPrices V M price) (M' : Buyer ≃ Copy) :
    ∑ i : Buyer, V i (M' i) ≤ ∑ i : Buyer, V i (M i) := by
  have hpM : (∑ i : Buyer, price (M i)) = ∑ c : Copy, price c := Equiv.sum_comp M price
  have hpM' : (∑ i : Buyer, price (M' i)) = ∑ c : Copy, price c := Equiv.sum_comp M' price
  have hnet : ∑ i : Buyer, (V i (M' i) - price (M' i)) ≤
      ∑ i : Buyer, (V i (M i) - price (M i)) :=
    Finset.sum_le_sum fun i _ => hsupp.2.2 i (M' i)
  simp only [Finset.sum_sub_distrib, hpM, hpM'] at hnet
  linarith

/-- **Option-family price, net-maximum, and raw-proximity bounds** (Section B.4, lines 1775–1778 &
1803): if each buyer `i`'s raw values in `Copy` lie in `[bar i - ε i, bar i + ε i]` with
`0 ≤ ε i ≤ η`, and `(M, price)` are minimum-zero supporting subtractive prices, then:
1. Every price lies in `[0, 2 η]`.
2. Each buyer's net maximum lies between her minimum and maximum raw values in the family, and
   within `ε i` of `bar i`.
3. Every copy's raw value is within `2 ε i ≤ 2 η` of `netMaxVal V M price i`. -/
theorem option_family_price_and_netMax_bounds
    {Buyer Copy : Type*} [Fintype Buyer] [Fintype Copy] [Nonempty Copy]
    (V : Buyer → Copy → ℝ) (M : Buyer ≃ Copy) (price : Copy → ℝ)
    (bar ε : Buyer → ℝ) {η : ℝ}
    (hε : ∀ i : Buyer, 0 ≤ ε i ∧ ε i ≤ η)
    (hV : ∀ (i : Buyer) (c : Copy), |V i c - bar i| ≤ ε i)
    (hsupp : IsMinZeroSupportingPrices V M price) :
    let hneC : (Finset.univ : Finset Copy).Nonempty := Finset.univ_nonempty
    (∀ c : Copy, price c ∈ Set.Icc (0 : ℝ) (2 * η)) ∧
    (∀ i : Buyer,
      Finset.univ.inf' hneC (V i) ≤ netMaxVal V M price i ∧
      netMaxVal V M price i ≤ Finset.univ.sup' hneC (V i)) ∧
    (∀ i : Buyer, |netMaxVal V M price i - bar i| ≤ ε i) ∧
    (∀ (i : Buyer) (c : Copy),
      |V i c - netMaxVal V M price i| ≤ 2 * ε i ∧
      |V i c - netMaxVal V M price i| ≤ 2 * η) := by
  intro hneC
  rcases hsupp with ⟨hp_nn, ⟨c₀, hc₀⟩, hnet_le⟩
  have hprice_bdd : ∀ c : Copy, price c ∈ Set.Icc (0 : ℝ) (2 * η) := by
    intro c
    refine ⟨hp_nn c, ?_⟩
    let i : Buyer := M.symm c
    have hMi : M i = c := M.apply_symm_apply c
    have hcmp := hnet_le i c₀
    rw [hMi, hc₀, sub_zero] at hcmp
    have h1 := abs_le.mp (hV i c)
    have h2 := abs_le.mp (hV i c₀)
    have hεi := (hε i).2
    linarith
  have hnet_minmax : ∀ i : Buyer,
      Finset.univ.inf' hneC (V i) ≤ netMaxVal V M price i ∧
      netMaxVal V M price i ≤ Finset.univ.sup' hneC (V i) := by
    intro i
    unfold netMaxVal
    refine ⟨?_, ?_⟩
    · have h1 : Finset.univ.inf' hneC (V i) ≤ V i c₀ :=
        Finset.inf'_le (V i) (Finset.mem_univ c₀)
      have h2 : V i c₀ ≤ V i (M i) - price (M i) := by
        simpa [hc₀] using hnet_le i c₀
      exact h1.trans h2
    · have h1 : V i (M i) - price (M i) ≤ V i (M i) := by linarith [hp_nn (M i)]
      exact h1.trans (Finset.le_sup' (V i) (Finset.mem_univ (M i)))
  have hnet_bar : ∀ i : Buyer, |netMaxVal V M price i - bar i| ≤ ε i := by
    intro i
    rcases hnet_minmax i with ⟨hlow, hhigh⟩
    have hinf_ge : bar i - ε i ≤ Finset.univ.inf' hneC (V i) := by
      rw [Finset.le_inf'_iff]
      intro c _; linarith [(abs_le.mp (hV i c)).1]
    have hsup_le : Finset.univ.sup' hneC (V i) ≤ bar i + ε i := by
      rw [Finset.sup'_le_iff]
      intro c _; linarith [(abs_le.mp (hV i c)).2]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hraw_prox : ∀ (i : Buyer) (c : Copy),
      |V i c - netMaxVal V M price i| ≤ 2 * ε i ∧
      |V i c - netMaxVal V M price i| ≤ 2 * η := by
    intro i c
    have h1 := hV i c
    have h2 := hnet_bar i
    have hdiff : |V i c - netMaxVal V M price i| ≤ 2 * ε i := by
      calc
        |V i c - netMaxVal V M price i|
          = |(V i c - bar i) - (netMaxVal V M price i - bar i)| := by ring_nf
        _ ≤ |V i c - bar i| + |netMaxVal V M price i - bar i| := abs_sub _ _
        _ ≤ ε i + ε i := add_le_add h1 h2
        _ = 2 * ε i := by ring
    exact ⟨hdiff, hdiff.trans (by linarith [(hε i).2])⟩
  exact ⟨hprice_bdd, hnet_minmax, hnet_bar, hraw_prox⟩

/-- **Premium approximation for median-centered option families `X` and `Y`**
(Section B.4, lines 1764–1782):
With target values `barX i = Λ * (1 + (q i - c₀) / 4)` and `barY i = Λ * (1 - (q i - c₀) / 4)`
rounded to tolerance `ε i` (`ε i ≤ η` for all buyers and `ε i ≤ δ` for designated buyers),
buyer `i`'s net premium `θ i = netMaxX i - netMaxY i` satisfies
`|θ i - (1 / 2) * Λ * (q i - c₀)| ≤ 2 * ε i` (hence `≤ 2 η`, and `≤ 2 δ` for designated buyers). -/
theorem option_premium_approx
    {Buyer CopyX CopyY : Type*} [Fintype Buyer] [Fintype CopyX] [Nonempty CopyX]
    [Fintype CopyY] [Nonempty CopyY] [DecidableEq Buyer]
    (VX : Buyer → CopyX → ℝ) (MX : Buyer ≃ CopyX) (priceX : CopyX → ℝ)
    (VY : Buyer → CopyY → ℝ) (MY : Buyer ≃ CopyY) (priceY : CopyY → ℝ)
    (q : Buyer → ℝ) (Λ c₀ η δ : ℝ)
    (Desig : Finset Buyer) (ε : Buyer → ℝ)
    (hε_nn : ∀ i : Buyer, 0 ≤ ε i)
    (hε_ord : ∀ i : Buyer, ε i ≤ η)
    (hε_des : ∀ i ∈ Desig, ε i ≤ δ)
    (hVX : ∀ (i : Buyer) (c : CopyX), |VX i c - Λ * (1 + (q i - c₀) / 4)| ≤ ε i)
    (hVY : ∀ (i : Buyer) (c : CopyY), |VY i c - Λ * (1 - (q i - c₀) / 4)| ≤ ε i)
    (hsuppX : IsMinZeroSupportingPrices VX MX priceX)
    (hsuppY : IsMinZeroSupportingPrices VY MY priceY) :
    let θ : Buyer → ℝ := fun i => netMaxVal VX MX priceX i - netMaxVal VY MY priceY i
    (∀ i : Buyer, |θ i - (1 / 2 : ℝ) * Λ * (q i - c₀)| ≤ 2 * ε i) ∧
    (∀ i : Buyer, |θ i - (1 / 2 : ℝ) * Λ * (q i - c₀)| ≤ 2 * η) ∧
    (∀ i ∈ Desig, |θ i - (1 / 2 : ℝ) * Λ * (q i - c₀)| ≤ 2 * δ) := by
  intro θ
  have hX := (option_family_price_and_netMax_bounds VX MX priceX
    (fun i => Λ * (1 + (q i - c₀) / 4)) ε (fun i => ⟨hε_nn i, hε_ord i⟩) hVX hsuppX).2.2.1
  have hY := (option_family_price_and_netMax_bounds VY MY priceY
    (fun i => Λ * (1 - (q i - c₀) / 4)) ε (fun i => ⟨hε_nn i, hε_ord i⟩) hVY hsuppY).2.2.1
  have hmain : ∀ i : Buyer, |θ i - (1 / 2 : ℝ) * Λ * (q i - c₀)| ≤ 2 * ε i := by
    intro i
    have hid : θ i - (1 / 2 : ℝ) * Λ * (q i - c₀) =
        (netMaxVal VX MX priceX i - Λ * (1 + (q i - c₀) / 4)) -
        (netMaxVal VY MY priceY i - Λ * (1 - (q i - c₀) / 4)) := by
      dsimp [θ]; ring
    rw [hid]
    calc
      |(netMaxVal VX MX priceX i - Λ * (1 + (q i - c₀) / 4)) -
          (netMaxVal VY MY priceY i - Λ * (1 - (q i - c₀) / 4))|
        ≤ |netMaxVal VX MX priceX i - Λ * (1 + (q i - c₀) / 4)| +
          |netMaxVal VY MY priceY i - Λ * (1 - (q i - c₀) / 4)| := abs_sub _ _
      _ ≤ ε i + ε i := add_le_add (hX i) (hY i)
      _ = 2 * ε i := by ring
  refine ⟨hmain, fun i => (hmain i).trans (by linarith [hε_ord i]),
    fun i hi => (hmain i).trans (by linarith [hε_des i hi])⟩

/-- 0-indexed median rank `(p - 1) / 2`, corresponding to 1-indexed rank `⌈p / 2⌉` among `p ≥ 1`
sorted buyers (Section B.4, lines 1764 & 1784). -/
def medianIdx (p : ℕ) : ℕ :=
  (p - 1) / 2

lemma medianIdx_lt {p : ℕ} (hp : 1 ≤ p) : medianIdx p < p := by
  unfold medianIdx; omega

lemma medianIdx_le_half (p : ℕ) : medianIdx p ≤ p / 2 ∧ p - 1 - medianIdx p ≤ p / 2 := by
  unfold medianIdx; omega

/-- **Order-statistic perturbation bound** (Section B.4, lines 1784–1785):
every order statistic changes by at most the largest pointwise perturbation `E`. -/
theorem sorted_order_stat_perturbation
    {Buyer : Type*} [Fintype Buyer]
    (u v : Buyer → ℝ) {E : ℝ}
    (hpert : ∀ i : Buyer, |u i - v i| ≤ E)
    (σ_u σ_v : Fin (Fintype.card Buyer) ≃ Buyer)
    (hmu : Monotone (u ∘ σ_u)) (hmv : Monotone (v ∘ σ_v))
    (k : Fin (Fintype.card Buyer)) :
    |u (σ_u k) - v (σ_v k)| ≤ E := by
  classical
  let p := Fintype.card Buyer
  have hle_side : ∀ (u' v' : Buyer → ℝ) (σ₁ σ₂ : Fin p ≃ Buyer),
      (∀ i, u' i - v' i ≤ E) → Monotone (u' ∘ σ₁) → Monotone (v' ∘ σ₂) →
      u' (σ₁ k) - v' (σ₂ k) ≤ E := by
    intro u' v' σ₁ σ₂ hdiff hm₁ hm₂
    let S : Finset Buyer :=
      (Finset.univ.filter (fun j : Fin p => j ≤ k)).map σ₂.toEmbedding
    let T : Finset Buyer :=
      (Finset.univ.filter (fun j : Fin p => k ≤ j)).map σ₁.toEmbedding
    have hScard : S.card = k.val + 1 := by
      dsimp [S]
      rw [Finset.card_map]
      let embS : Fin (k.val + 1) ↪ Fin p :=
        ⟨fun s => ⟨s.val, by have := s.isLt; have := k.isLt; omega⟩,
         fun s₁ s₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hEq : Finset.univ.filter (fun j : Fin p => j ≤ k) = Finset.univ.map embS := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.le_iff_val_le_val]
        constructor
        · intro h
          refine ⟨⟨j.val, by omega⟩, ?_⟩
          apply Fin.ext; rfl
        · rintro ⟨t, rfl⟩
          change t.val ≤ k.val
          have := t.isLt
          omega
      rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hTcard : T.card = p - k.val := by
      dsimp [T]
      rw [Finset.card_map]
      let embT : Fin (p - k.val) ↪ Fin p :=
        ⟨fun s => ⟨k.val + s.val, by have := s.isLt; have := k.isLt; omega⟩,
         fun s₁ s₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      have hEq : Finset.univ.filter (fun j : Fin p => k ≤ j) = Finset.univ.map embT := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.le_iff_val_le_val]
        constructor
        · intro hge
          refine ⟨⟨j.val - k.val, by have := j.isLt; omega⟩, ?_⟩
          apply Fin.ext
          change k.val + (j.val - k.val) = j.val
          omega
        · rintro ⟨t, rfl⟩
          change k.val ≤ k.val + t.val
          omega
      rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hinter : (S ∩ T).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hunion_le : (S ∪ T).card ≤ p := Finset.card_le_univ (S ∪ T)
      have hadd := Finset.card_union_add_card_inter S T
      rw [hempty, Finset.card_empty, hScard, hTcard] at hadd
      have := k.isLt
      omega
    obtain ⟨i, hiST⟩ := hinter
    rcases Finset.mem_inter.mp hiST with ⟨hiS, hiT⟩
    rcases Finset.mem_map.mp hiS with ⟨j₂, hj₂_mem, hj₂_eq⟩
    rcases Finset.mem_map.mp hiT with ⟨j₁, hj₁_mem, hj₁_eq⟩
    have hj₂_le : j₂ ≤ k := (Finset.mem_filter.mp hj₂_mem).2
    have hk_le_j₁ : k ≤ j₁ := (Finset.mem_filter.mp hj₁_mem).2
    have hu_le : u' (σ₁ k) ≤ u' i := by
      rw [← hj₁_eq]; exact hm₁ hk_le_j₁
    have hv_ge : v' i ≤ v' (σ₂ k) := by
      rw [← hj₂_eq]; exact hm₂ hj₂_le
    have hdi := hdiff i
    linarith
  have h1 := hle_side u v σ_u σ_v (fun i => (abs_le.mp (hpert i)).2) hmu hmv
  have h2 := hle_side v u σ_v σ_u
    (fun i => by have h := hpert i; rw [abs_sub_comm] at h; exact (abs_le.mp h).2) hmv hmu
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Structure packaging the maximal gap-`≤ g` block around median rank `⌈p / 2⌉`
(Section B.4, lines 1783–1790). -/
structure MedianBlockSplit (Buyer : Type*) where
  L : ℕ
  R : ℕ
  Below : Finset Buyer
  Block : Finset Buyer
  Above : Finset Buyer
  θ_min_block : ℝ
  θ_max_block : ℝ

/-- **Maximal gap-`≤ g` median block theorem** (Section B.4, lines 1783–1790):
With `c₀` at rank `⌈p / 2⌉` (`medianIdx p`) of `q` among the `p ≥ 1` positive buyers and
`g > 0`, taking in `θ`-sorted order the maximal block `[L, R]` containing `medianIdx p` whose
successive gaps are at most `g` gives a partition `Below ⊔ Block ⊔ Above` of `Buyer` with
`a = Above.card` and `b = Below.card` such that:
1. `Block` has width `θ_max_block - θ_min_block < p * g`, with `θ < θ_min_block - g` on `Below`
   and `θ > θ_max_block + g` on `Above`.
2. When `p * g < Λ * d / 2 - 4 * δ`, `Block` contains `≤ 1` designated buyer, so `a + b ≥ t - 1`.
3. When `p * g ≤ η`, every buyer `i ∈ Block` satisfies `|θ i| ≤ 3 * η`.
4. `a ≤ p / 2` and `b ≤ p / 2`. -/
theorem exists_median_block_split
    {Buyer : Type*} [Fintype Buyer] [DecidableEq Buyer]
    (hp_pos : 1 ≤ Fintype.card Buyer)
    (q θ : Buyer → ℝ)
    (σ_q : Fin (Fintype.card Buyer) ≃ Buyer) (hmq : Monotone (q ∘ σ_q))
    {Λ d η δ g : ℝ} (hΛ : 0 ≤ Λ) (hg : 0 < g)
    (Desig : Finset Buyer)
    (hdes_sep : ∀ i₁ ∈ Desig, ∀ i₂ ∈ Desig, i₁ ≠ i₂ → d ≤ |q i₁ - q i₂|)
    (hθ_ord : ∀ i : Buyer,
      |θ i - (1 / 2 : ℝ) * Λ * (q i - q (σ_q ⟨medianIdx (Fintype.card Buyer), medianIdx_lt hp_pos⟩))| ≤
        2 * η)
    (hθ_des : ∀ i ∈ Desig,
      |θ i - (1 / 2 : ℝ) * Λ * (q i - q (σ_q ⟨medianIdx (Fintype.card Buyer), medianIdx_lt hp_pos⟩))| ≤
        2 * δ) :
    let p := Fintype.card Buyer
    let t := Desig.card
    ∃ S : MedianBlockSplit Buyer,
      Disjoint S.Below S.Block ∧ Disjoint S.Below S.Above ∧ Disjoint S.Block S.Above ∧
      S.Below ∪ S.Block ∪ S.Above = Finset.univ ∧
      S.Block.Nonempty ∧
      S.Above.card ≤ p / 2 ∧ S.Below.card ≤ p / 2 ∧
      S.Above.card + S.Below.card + S.Block.card = p ∧
      S.θ_max_block - S.θ_min_block < (p : ℝ) * g ∧
      (∃ i ∈ S.Block, S.θ_min_block = θ i) ∧
      (∃ i ∈ S.Block, S.θ_max_block = θ i) ∧
      (∀ i ∈ S.Block, S.θ_min_block ≤ θ i ∧ θ i ≤ S.θ_max_block) ∧
      (∀ i ∈ S.Above, S.θ_max_block + g < θ i) ∧
      (∀ i ∈ S.Below, θ i < S.θ_min_block - g) ∧
      ((p : ℝ) * g < Λ * d / 2 - 4 * δ →
        (Desig ∩ S.Block).card ≤ 1 ∧ t - 1 ≤ S.Above.card + S.Below.card) ∧
      ((p : ℝ) * g ≤ η → ∀ i ∈ S.Block, |θ i| ≤ 3 * η) := by
  classical
  intro p t
  let m : ℕ := medianIdx p
  have hm_lt : m < p := medianIdx_lt hp_pos
  let c₀ : ℝ := q (σ_q ⟨m, hm_lt⟩)
  let eB : Buyer ≃ Fin p := Fintype.equivFin Buyer
  let σ_θ : Fin p ≃ Buyer := (Tuple.sort (θ ∘ eB.symm)).trans eB.symm
  have hmθ : Monotone (θ ∘ σ_θ) := Tuple.monotone_sort (θ ∘ eB.symm)
  -- Median premium is within `2 η` of `0`.
  have hmed_θ : |θ (σ_θ ⟨m, hm_lt⟩)| ≤ 2 * η := by
    let v : Buyer → ℝ := fun i => (1 / 2 : ℝ) * Λ * (q i - c₀)
    have hmv : Monotone (v ∘ σ_q) := by
      intro j₁ j₂ hj
      dsimp [v]
      have hq12 : q (σ_q j₁) ≤ q (σ_q j₂) := hmq hj
      nlinarith
    have hpert := sorted_order_stat_perturbation θ v hθ_ord σ_θ σ_q hmθ hmv ⟨m, hm_lt⟩
    have hv_m : v (σ_q ⟨m, hm_lt⟩) = 0 := by simp [v, c₀]
    simpa [hv_m] using hpert
  -- Define maximal gap-`≤ g` block `[L, R]` around `m`.
  let smallGaps : ℕ → ℕ → Prop := fun l r =>
    ∀ (j : ℕ) (hj1 : j + 1 < p), l ≤ j → j < r →
      θ (σ_θ ⟨j + 1, hj1⟩) - θ (σ_θ ⟨j, Nat.lt_of_succ_lt hj1⟩) ≤ g
  let leftCands : Finset ℕ := (Finset.range (m + 1)).filter (fun l => smallGaps l m)
  have hm_left : m ∈ leftCands := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self m), ?_⟩
    intro j _ h1 h2; omega
  let L : ℕ := leftCands.min' ⟨m, hm_left⟩
  have hL_mem : L ∈ leftCands := Finset.min'_mem leftCands ⟨m, hm_left⟩
  have hL_le_m : L ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hL_mem).1)
  have hL_gaps : smallGaps L m := (Finset.mem_filter.mp hL_mem).2
  let rightCands : Finset ℕ := (Finset.range p).filter (fun r => m ≤ r ∧ smallGaps m r)
  have hm_right : m ∈ rightCands := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, le_rfl, ?_⟩
    intro j _ h1 h2; omega
  let R : ℕ := rightCands.max' ⟨m, hm_right⟩
  have hR_mem : R ∈ rightCands := Finset.max'_mem rightCands ⟨m, hm_right⟩
  have hR_lt_p : R < p := Finset.mem_range.mp (Finset.mem_filter.mp hR_mem).1
  have hm_le_R : m ≤ R := (Finset.mem_filter.mp hR_mem).2.1
  have hR_gaps : smallGaps m R := (Finset.mem_filter.mp hR_mem).2.2
  have hL_lt_p : L < p := lt_of_le_of_lt hL_le_m hm_lt
  have hLR_gaps : smallGaps L R := by
    intro j hj1 hLj hjR
    by_cases hjm : j < m
    · exact hL_gaps j hj1 hLj hjm
    · exact hR_gaps j hj1 (by omega) hjR
  -- Boundary gap properties from minimality of `L` and maximality of `R`.
  have hL_break : ∀ hL0 : 0 < L,
      g < θ (σ_θ ⟨L, hL_lt_p⟩) - θ (σ_θ ⟨L - 1, by omega⟩) := by
    intro hL0
    by_contra hnot
    push Not at hnot
    have hprev_mem : L - 1 ∈ leftCands := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      intro j hj1 h1 h2
      rcases eq_or_lt_of_le h1 with hEq | hlt
      · have hjEq : j = L - 1 := hEq.symm
        subst hjEq
        have hsub1 : L - 1 + 1 = L := by omega
        have hidx1 : (⟨L - 1 + 1, hj1⟩ : Fin p) = ⟨L, hL_lt_p⟩ := Fin.ext hsub1
        rw [hidx1]
        exact hnot
      · exact hL_gaps j hj1 (by omega) h2
    have hmin_le : L ≤ L - 1 := Finset.min'_le leftCands (L - 1) hprev_mem
    omega
  have hR_break : ∀ hR1 : R + 1 < p,
      g < θ (σ_θ ⟨R + 1, hR1⟩) - θ (σ_θ ⟨R, hR_lt_p⟩) := by
    intro hR1
    by_contra hnot
    push Not at hnot
    have hnext_mem : R + 1 ∈ rightCands := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hR1, by omega, ?_⟩
      intro j hj1 h1 h2
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ h2) with hEq | hlt
      · subst hEq
        exact hnot
      · exact hR_gaps j hj1 h1 hlt
    have hle_max : R + 1 ≤ R := Finset.le_max' rightCands (R + 1) hnext_mem
    omega
  -- Telescoping width across `[L, R]`.
  have hwidth_le : θ (σ_θ ⟨R, hR_lt_p⟩) - θ (σ_θ ⟨L, hL_lt_p⟩) ≤ ((R - L : ℕ) : ℝ) * g := by
    let F : ℕ → ℝ := fun j => if h : j < p then θ (σ_θ ⟨j, h⟩) else 0
    have htel := sum_range_telescope F L (R - L)
    have hLR_add : L + (R - L) = R := by omega
    rw [hLR_add] at htel
    simp only [F, hR_lt_p, hL_lt_p, ↓reduceDIte] at htel
    rw [← htel]
    calc
      ∑ k ∈ Finset.range (R - L), (F (L + k + 1) - F (L + k))
        ≤ ∑ _k ∈ Finset.range (R - L), g := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          have hk1 : L + k + 1 < p := by omega
          have hk0 : L + k < p := by omega
          simp only [F, hk1, hk0, ↓reduceDIte]
          exact hLR_gaps (L + k) hk1 (by omega) (by omega)
      _ = ((R - L : ℕ) : ℝ) * g := by simp
  have hwidth_lt : θ (σ_θ ⟨R, hR_lt_p⟩) - θ (σ_θ ⟨L, hL_lt_p⟩) < (p : ℝ) * g := by
    have hRL_lt : ((R - L : ℕ) : ℝ) < (p : ℝ) := by
      have : R - L < p := by omega
      exact_mod_cast this
    exact lt_of_le_of_lt hwidth_le (mul_lt_mul_of_pos_right hRL_lt hg)
  -- Partition `Buyer` into `Below`, `Block`, `Above`.
  let Below : Finset Buyer := Finset.univ.filter (fun i => (σ_θ.symm i).val < L)
  let Block : Finset Buyer := Finset.univ.filter (fun i => L ≤ (σ_θ.symm i).val ∧ (σ_θ.symm i).val ≤ R)
  let Above : Finset Buyer := Finset.univ.filter (fun i => R < (σ_θ.symm i).val)
  let θmin : ℝ := θ (σ_θ ⟨L, hL_lt_p⟩)
  let θmax : ℝ := θ (σ_θ ⟨R, hR_lt_p⟩)
  have hd1 : Disjoint Below Block := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Below, Block, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hd2 : Disjoint Below Above := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Below, Above, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hd3 : Disjoint Block Above := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Block, Above, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hcov : Below ∪ Block ∪ Above = Finset.univ := by
    ext i
    simp only [Below, Block, Above, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    omega
  have hBlock_ne : Block.Nonempty := ⟨σ_θ ⟨m, hm_lt⟩, by
    simp only [Block, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    exact ⟨hL_le_m, hm_le_R⟩⟩
  have hBelow_card : Below.card = L := by
    let emb : Fin L ↪ Buyer :=
      ⟨fun j => σ_θ ⟨j.val, lt_of_lt_of_le j.isLt hL_lt_p.le⟩,
       fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val (σ_θ.injective h); simpa using this)⟩
    have hEq : Below = Finset.univ.map emb := by
      ext i
      simp only [Below, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hlt
        refine ⟨⟨(σ_θ.symm i).val, hlt⟩, ?_⟩
        change σ_θ ⟨(σ_θ.symm i).val, lt_of_lt_of_le hlt hL_lt_p.le⟩ = i
        have h1 : (⟨(σ_θ.symm i).val, lt_of_lt_of_le hlt hL_lt_p.le⟩ : Fin p) = σ_θ.symm i :=
          Fin.ext rfl
        rw [h1, σ_θ.apply_symm_apply]
      · rintro ⟨j, rfl⟩
        change (σ_θ.symm (σ_θ ⟨j.val, lt_of_lt_of_le j.isLt hL_lt_p.le⟩)).val < L
        rw [Equiv.symm_apply_apply]
        exact j.isLt
    rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hAbove_card : Above.card = p - 1 - R := by
    let emb : Fin (p - 1 - R) ↪ Buyer :=
      ⟨fun j => σ_θ ⟨R + 1 + j.val, by have := j.isLt; omega⟩,
       fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val (σ_θ.injective h); dsimp at this; omega)⟩
    have hEq : Above = Finset.univ.map emb := by
      ext i
      simp only [Above, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hgt
        have hlt_p : R + 1 + ((σ_θ.symm i).val - (R + 1)) < p := by
          have := (σ_θ.symm i).isLt; omega
        refine ⟨⟨(σ_θ.symm i).val - (R + 1), by have := (σ_θ.symm i).isLt; omega⟩, ?_⟩
        change σ_θ ⟨R + 1 + ((σ_θ.symm i).val - (R + 1)), hlt_p⟩ = i
        have h1 : (⟨R + 1 + ((σ_θ.symm i).val - (R + 1)), hlt_p⟩ : Fin p) = σ_θ.symm i :=
          Fin.ext (by dsimp; omega)
        rw [h1, σ_θ.apply_symm_apply]
      · rintro ⟨j, rfl⟩
        change R < (σ_θ.symm (σ_θ ⟨R + 1 + j.val, _⟩)).val
        rw [Equiv.symm_apply_apply]
        dsimp; omega
    rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hm_bounds := medianIdx_le_half p
  have ha_le : Above.card ≤ p / 2 := by rw [hAbove_card]; dsimp [m] at hR_lt_p hm_le_R; omega
  have hb_le : Below.card ≤ p / 2 := by rw [hBelow_card]; dsimp [m] at hL_le_m; omega
  have hsum_cards : Above.card + Below.card + Block.card = p := by
    have h1 : (Below ∪ Block ∪ Above).card = p := by rw [hcov]; simp [p]
    have hd12_3 : Disjoint (Below ∪ Block) Above := Finset.disjoint_union_left.mpr ⟨hd2, hd3⟩
    rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd1] at h1
    omega
  have hon_block : ∀ i ∈ Block, θmin ≤ θ i ∧ θ i ≤ θmax := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
    have hi_eq : i = σ_θ (σ_θ.symm i) := (σ_θ.apply_symm_apply i).symm
    refine ⟨?_, ?_⟩
    · rw [hi_eq]; exact hmθ (Fin.le_iff_val_le_val.mpr h1)
    · rw [hi_eq]; exact hmθ (Fin.le_iff_val_le_val.mpr h2)
  have h_above_θ : ∀ i ∈ Above, θmax + g < θ i := by
    intro i hi
    have hgt : R < (σ_θ.symm i).val := (Finset.mem_filter.mp hi).2
    have hR1 : R + 1 < p := lt_of_le_of_lt (Nat.succ_le_of_lt hgt) (σ_θ.symm i).isLt
    have hbrk := hR_break hR1
    have hle : θ (σ_θ ⟨R + 1, hR1⟩) ≤ θ i := by
      conv_rhs => rw [← σ_θ.apply_symm_apply i]
      exact hmθ (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hgt))
    dsimp [θmax]; linarith
  have h_below_θ : ∀ i ∈ Below, θ i < θmin - g := by
    intro i hi
    have hlt : (σ_θ.symm i).val < L := (Finset.mem_filter.mp hi).2
    have hL0 : 0 < L := lt_of_le_of_lt (Nat.zero_le _) hlt
    have hbrk := hL_break hL0
    have hle : θ i ≤ θ (σ_θ ⟨L - 1, by omega⟩) := by
      conv_lhs => rw [← σ_θ.apply_symm_apply i]
      exact hmθ (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
    dsimp [θmin]; linarith
  have hL_in_block : σ_θ ⟨L, hL_lt_p⟩ ∈ Block := by
    simp only [Block, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    exact ⟨le_rfl, hL_le_m.trans hm_le_R⟩
  have hR_in_block : σ_θ ⟨R, hR_lt_p⟩ ∈ Block := by
    simp only [Block, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    exact ⟨hL_le_m.trans hm_le_R, le_rfl⟩
  refine ⟨⟨L, R, Below, Block, Above, θmin, θmax⟩,
    hd1, hd2, hd3, hcov, hBlock_ne, ha_le, hb_le, hsum_cards, hwidth_lt,
    ⟨σ_θ ⟨L, hL_lt_p⟩, hL_in_block, rfl⟩, ⟨σ_θ ⟨R, hR_lt_p⟩, hR_in_block, rfl⟩,
    hon_block, h_above_θ, h_below_θ, ?_, ?_⟩
  · intro hdes_gap
    have hcard_le1 : (Desig ∩ Block).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro i₁ hi₁ i₂ hi₂
      by_contra hne
      rcases Finset.mem_inter.mp hi₁ with ⟨hd₁, hb₁⟩
      rcases Finset.mem_inter.mp hi₂ with ⟨hd₂, hb₂⟩
      have hq_sep : d ≤ |q i₁ - q i₂| := hdes_sep i₁ hd₁ i₂ hd₂ hne
      have hd_approx1 := hθ_des i₁ hd₁
      have hd_approx2 := hθ_des i₂ hd₂
      have hmid_diff : Λ * d / 2 ≤ |(1 / 2 : ℝ) * Λ * (q i₁ - c₀) - (1 / 2 : ℝ) * Λ * (q i₂ - c₀)| := by
        have hEq : (1 / 2 : ℝ) * Λ * (q i₁ - c₀) - (1 / 2 : ℝ) * Λ * (q i₂ - c₀) =
            ((1 / 2 : ℝ) * Λ) * (q i₁ - q i₂) := by ring
        rw [hEq, abs_mul, abs_of_nonneg (by positivity)]
        nlinarith
      have hθ_sep : Λ * d / 2 - 4 * δ ≤ |θ i₁ - θ i₂| := by
        have htri : |(1 / 2 : ℝ) * Λ * (q i₁ - c₀) - (1 / 2 : ℝ) * Λ * (q i₂ - c₀)| ≤
            |θ i₁ - θ i₂| + |θ i₁ - (1 / 2 : ℝ) * Λ * (q i₁ - c₀)| +
            |θ i₂ - (1 / 2 : ℝ) * Λ * (q i₂ - c₀)| := by
          have hid : (1 / 2 : ℝ) * Λ * (q i₁ - c₀) - (1 / 2 : ℝ) * Λ * (q i₂ - c₀) =
              ((θ i₁ - θ i₂) - (θ i₁ - (1 / 2 : ℝ) * Λ * (q i₁ - c₀))) +
              (θ i₂ - (1 / 2 : ℝ) * Λ * (q i₂ - c₀)) := by ring
          rw [hid]
          exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        linarith
      rcases hon_block i₁ hb₁ with ⟨hmin1, hmax1⟩
      rcases hon_block i₂ hb₂ with ⟨hmin2, hmax2⟩
      have hθ_ub : |θ i₁ - θ i₂| ≤ θmax - θmin := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hdes_part : Desig.card ≤ Below.card + (Desig ∩ Block).card + Above.card := by
      have hcovD : Desig = (Desig ∩ Below) ∪ (Desig ∩ Block) ∪ (Desig ∩ Above) := by
        rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left, hcov,
          Finset.inter_univ]
      have huc : Desig.card ≤ (Desig ∩ Below).card + (Desig ∩ Block).card + (Desig ∩ Above).card := by
        conv_lhs => rw [hcovD]
        exact (Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      have h1 : (Desig ∩ Below).card ≤ Below.card := Finset.card_le_card Finset.inter_subset_right
      have h2 : (Desig ∩ Above).card ≤ Above.card := Finset.card_le_card Finset.inter_subset_right
      omega
    exact ⟨hcard_le1, by dsimp [t]; omega⟩
  · intro hpg_le i hi
    rcases hon_block i hi with ⟨hmin_i, hmax_i⟩
    have hm_in_block : σ_θ ⟨m, hm_lt⟩ ∈ Block := by
      simp only [Block, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      exact ⟨hL_le_m, hm_le_R⟩
    rcases hon_block (σ_θ ⟨m, hm_lt⟩) hm_in_block with ⟨hmin_m, hmax_m⟩
    have hdist_m : |θ i - θ (σ_θ ⟨m, hm_lt⟩)| ≤ θmax - θmin :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      |θ i| = |θ (σ_θ ⟨m, hm_lt⟩) + (θ i - θ (σ_θ ⟨m, hm_lt⟩))| := by ring_nf
      _ ≤ |θ (σ_θ ⟨m, hm_lt⟩)| + |θ i - θ (σ_θ ⟨m, hm_lt⟩)| := abs_add_le _ _
      _ ≤ 2 * η + (p : ℝ) * g := add_le_add hmed_θ (hdist_m.trans hwidth_lt.le)
      _ ≤ 3 * η := by linarith

/-- Raw option evaluation across `CopyX ⊕ CopyY`. -/
def rawOptionVal {Buyer CopyX CopyY : Type*}
    (VX : Buyer → CopyX → ℝ) (VY : Buyer → CopyY → ℝ)
    (i : Buyer) : CopyX ⊕ CopyY → ℝ
  | Sum.inl cX => VX i cX
  | Sum.inr cY => VY i cY

/-- Adjusted option price across `CopyX ⊕ CopyY` after shifting all `X`-prices by `x`. -/
def adjOptionPrice {CopyX CopyY : Type*}
    (priceX : CopyX → ℝ) (priceY : CopyY → ℝ) (x : ℝ) : CopyX ⊕ CopyY → ℝ
  | Sum.inl cX => priceX cX + x
  | Sum.inr cY => priceY cY

/-- **Price shift `x`, primary net favorites, `> t / 3` child-side balance, and secondary copy
allocation with raw shortfall `≤ 7 η`** (Section B.4, lines 1789–1805):
Given the median block split `S` with `a = S.Above.card ≤ p / 2` and `b = S.Below.card ≤ p / 2`:
1. The price shift `x` (`S.θ_max_block + g / 2` if `b ≤ a`, else `S.θ_min_block - g / 2`) satisfies
   `|x| ≤ 4 η`, and all adjusted prices have pairwise difference `≤ 2 η + |x| ≤ 6 η`.
2. Partitioning `Buyer` into `SideX` and `SideY` (`Above` vs `Block ∪ Below` if `b ≤ a`, and
   `Block ∪ Above` vs `Below` if `a < b`), every buyer's primary piece (`MX i` on `SideX`, `MY i`
   on `SideY`) beats every same-family copy in adjusted net value and beats **every** opposite-family
   copy by at least `g / 2`.
3. When `t - 1 ≤ a + b`, `(Finset.univ \ C_pos).card ≤ s`, `r - s ≤ t`, and `8 * (s + 1) < r`,
   both `SideX ∩ C_pos` and `SideY ∩ C_pos` contain strictly more than `t / 3` members.
4. All `p` remaining unused copies of `CopyX ⊕ CopyY` can be assigned bijectively as secondary
   pieces `secChoice : Buyer ↪ CopyX ⊕ CopyY` (disjoint from all primary pieces, giving `X` above
   the block, `Y` below, and one remaining copy to each block buyer) with raw second-piece
   shortfall `≤ 7 η` against **every** copy in `CopyX ⊕ CopyY`. -/
theorem primary_and_secondary_option_split
    {Buyer CopyX CopyY : Type*} [Fintype Buyer] [DecidableEq Buyer]
    [Fintype CopyX] [DecidableEq CopyX] [Nonempty CopyX]
    [Fintype CopyY] [DecidableEq CopyY] [Nonempty CopyY]
    (hcardX : Fintype.card CopyX = Fintype.card Buyer)
    (hcardY : Fintype.card CopyY = Fintype.card Buyer)
    (VX : Buyer → CopyX → ℝ) (MX : Buyer ≃ CopyX) (priceX : CopyX → ℝ)
    (VY : Buyer → CopyY → ℝ) (MY : Buyer ≃ CopyY) (priceY : CopyY → ℝ)
    (barX barY ε : Buyer → ℝ) {η g : ℝ}
    (hε : ∀ i : Buyer, 0 ≤ ε i ∧ ε i ≤ η)
    (hVX : ∀ i c, |VX i c - barX i| ≤ ε i)
    (hVY : ∀ i c, |VY i c - barY i| ≤ ε i)
    (hsuppX : IsMinZeroSupportingPrices VX MX priceX)
    (hsuppY : IsMinZeroSupportingPrices VY MY priceY)
    (hg_pos : 0 < g) (hg_eta : g ≤ 2 * η)
    (S : MedianBlockSplit Buyer)
    (hd1 : Disjoint S.Below S.Block) (hd2 : Disjoint S.Below S.Above)
    (hd3 : Disjoint S.Block S.Above)
    (hcov : S.Below ∪ S.Block ∪ S.Above = Finset.univ)
    (hBlock_ne : S.Block.Nonempty)
    (ha_half : S.Above.card ≤ Fintype.card Buyer / 2)
    (hb_half : S.Below.card ≤ Fintype.card Buyer / 2)
    (hon_block : ∀ i ∈ S.Block,
      S.θ_min_block ≤ netMaxVal VX MX priceX i - netMaxVal VY MY priceY i ∧
      netMaxVal VX MX priceX i - netMaxVal VY MY priceY i ≤ S.θ_max_block)
    (hblock_3eta : ∀ i ∈ S.Block, |netMaxVal VX MX priceX i - netMaxVal VY MY priceY i| ≤ 3 * η)
    (habove_θ : ∀ i ∈ S.Above,
      S.θ_max_block + g < netMaxVal VX MX priceX i - netMaxVal VY MY priceY i)
    (hbelow_θ : ∀ i ∈ S.Below,
      netMaxVal VX MX priceX i - netMaxVal VY MY priceY i < S.θ_min_block - g)
    (hminmax_ord : S.θ_min_block ∈ (S.Block.image (fun i => netMaxVal VX MX priceX i - netMaxVal VY MY priceY i)) ∧
                   S.θ_max_block ∈ (S.Block.image (fun i => netMaxVal VX MX priceX i - netMaxVal VY MY priceY i))) :
    let a := S.Above.card
    let b := S.Below.card
    let x : ℝ := if b ≤ a then S.θ_max_block + g / 2 else S.θ_min_block - g / 2
    let SideX : Finset Buyer := if b ≤ a then S.Above else S.Block ∪ S.Above
    let SideY : Finset Buyer := if b ≤ a then S.Block ∪ S.Below else S.Below
    let primChoice : Buyer → CopyX ⊕ CopyY :=
      fun i => if i ∈ SideX then Sum.inl (MX i) else Sum.inr (MY i)
    (|x| ≤ 4 * η) ∧
    (∀ c₁ c₂ : CopyX ⊕ CopyY,
      |adjOptionPrice priceX priceY x c₁ - adjOptionPrice priceX priceY x c₂| ≤ 2 * η + |x| ∧
      2 * η + |x| ≤ 6 * η) ∧
    Disjoint SideX SideY ∧ (SideX ∪ SideY = Finset.univ) ∧
    Function.Injective primChoice ∧
    (∀ i ∈ SideX,
      (∀ cX : CopyX, VX i cX - (priceX cX + x) ≤
        rawOptionVal VX VY i (primChoice i) - adjOptionPrice priceX priceY x (primChoice i)) ∧
      (∀ cY : CopyY, (VY i cY - priceY cY) + g / 2 ≤
        rawOptionVal VX VY i (primChoice i) - adjOptionPrice priceX priceY x (primChoice i))) ∧
    (∀ i ∈ SideY,
      (∀ cY : CopyY, VY i cY - priceY cY ≤
        rawOptionVal VX VY i (primChoice i) - adjOptionPrice priceX priceY x (primChoice i)) ∧
      (∀ cX : CopyX, (VX i cX - (priceX cX + x)) + g / 2 ≤
        rawOptionVal VX VY i (primChoice i) - adjOptionPrice priceX priceY x (primChoice i))) ∧
    (∀ (C_pos : Finset Buyer) (r s t : ℕ),
      t - 1 ≤ a + b → (Finset.univ \ C_pos).card ≤ s → r - s ≤ t → 8 * (s + 1) < r →
      (t : ℝ) / 3 < ((SideX ∩ C_pos).card : ℝ) ∧ (t : ℝ) / 3 < ((SideY ∩ C_pos).card : ℝ)) ∧
    (∃ secChoice : Buyer → CopyX ⊕ CopyY,
      Function.Injective secChoice ∧
      (∀ i j : Buyer, primChoice i ≠ secChoice j) ∧
      (∀ i ∈ S.Above, ∃ cX, secChoice i = Sum.inl cX) ∧
      (∀ i ∈ S.Below, ∃ cY, secChoice i = Sum.inr cY) ∧
      (∀ (i : Buyer) (c : CopyX ⊕ CopyY),
        rawOptionVal VX VY i c - rawOptionVal VX VY i (secChoice i) ≤ 7 * η)) := by
  classical
  intro a b x SideX SideY primChoice
  let p := Fintype.card Buyer
  let θ : Buyer → ℝ := fun i => netMaxVal VX MX priceX i - netMaxVal VY MY priceY i
  obtain ⟨hpX_bdd, _, _, hrawX_prox⟩ :=
    option_family_price_and_netMax_bounds VX MX priceX barX ε hε hVX hsuppX
  obtain ⟨hpY_bdd, _, _, hrawY_prox⟩ :=
    option_family_price_and_netMax_bounds VY MY priceY barY ε hε hVY hsuppY
  have hη_nn : 0 ≤ η := by linarith [hg_pos, hg_eta]
  -- Bounds `|θ_min_block| ≤ 3 η` and `|θ_max_block| ≤ 3 η`.
  have hθmin_abs : |S.θ_min_block| ≤ 3 * η := by
    rcases Finset.mem_image.mp hminmax_ord.1 with ⟨i, hi, hEq⟩
    rw [← hEq]; exact hblock_3eta i hi
  have hθmax_abs : |S.θ_max_block| ≤ 3 * η := by
    rcases Finset.mem_image.mp hminmax_ord.2 with ⟨i, hi, hEq⟩
    rw [← hEq]; exact hblock_3eta i hi
  have hx_abs : |x| ≤ 4 * η := by
    dsimp [x]
    split_ifs
    · calc
        |S.θ_max_block + g / 2| ≤ |S.θ_max_block| + |g / 2| := abs_add_le _ _
        _ ≤ 3 * η + η := add_le_add hθmax_abs (by rw [abs_of_pos (by linarith)]; linarith)
        _ = 4 * η := by ring
    · calc
        |S.θ_min_block - g / 2| ≤ |S.θ_min_block| + |g / 2| := abs_sub _ _
        _ ≤ 3 * η + η := add_le_add hθmin_abs (by rw [abs_of_pos (by linarith)]; linarith)
        _ = 4 * η := by ring
  have hadj_range : ∀ c₁ c₂ : CopyX ⊕ CopyY,
      |adjOptionPrice priceX priceY x c₁ - adjOptionPrice priceX priceY x c₂| ≤ 2 * η + |x| ∧
      2 * η + |x| ≤ 6 * η := by
    have hadj_bounds : ∀ c : CopyX ⊕ CopyY,
        min 0 x ≤ adjOptionPrice priceX priceY x c ∧
        adjOptionPrice priceX priceY x c ≤ 2 * η + max 0 x := by
      rintro (cX | cY)
      · rcases hpX_bdd cX with ⟨h0, h2⟩
        dsimp [adjOptionPrice]
        exact ⟨le_trans (min_le_right 0 x) (by linarith),
          by linarith [le_max_right (0 : ℝ) x]⟩
      · rcases hpY_bdd cY with ⟨h0, h2⟩
        dsimp [adjOptionPrice]
        exact ⟨le_trans (min_le_left 0 x) h0,
          by linarith [le_max_left (0 : ℝ) x]⟩
    have hspan_eq : (2 * η + max 0 x) - min 0 x = 2 * η + |x| := by
      by_cases hx0 : 0 ≤ x
      · rw [max_eq_right hx0, min_eq_left hx0, abs_of_nonneg hx0]; ring
      · have hle : x ≤ 0 := le_of_not_ge hx0
        rw [max_eq_left hle, min_eq_right hle, abs_of_nonpos hle]; ring
    intro c₁ c₂
    rcases hadj_bounds c₁ with ⟨hl1, hu1⟩
    rcases hadj_bounds c₂ with ⟨hl2, hu2⟩
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩
  have hSide_disj : Disjoint SideX SideY := by
    dsimp [SideX, SideY]
    split_ifs
    · exact Finset.disjoint_union_right.mpr ⟨hd3.symm, hd2.symm⟩
    · exact Finset.disjoint_union_left.mpr ⟨hd1.symm, hd2.symm⟩
  have hSide_cov : SideX ∪ SideY = Finset.univ := by
    dsimp [SideX, SideY]
    split_ifs
    · ext i; have hi : i ∈ S.Below ∪ S.Block ∪ S.Above := by rw [hcov]; exact Finset.mem_univ i
      simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hi ⊢; tauto
    · ext i; have hi : i ∈ S.Below ∪ S.Block ∪ S.Above := by rw [hcov]; exact Finset.mem_univ i
      simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hi ⊢; tauto
  have hprim_inj : Function.Injective primChoice := by
    intro i₁ i₂ hEq
    dsimp [primChoice] at hEq
    by_cases h1 : i₁ ∈ SideX <;> by_cases h2 : i₂ ∈ SideX
    · simp only [h1, h2, ↓reduceIte, Sum.inl.injEq] at hEq
      exact MX.injective hEq
    · simp only [h1, h2, ↓reduceIte, reduceCtorEq] at hEq
    · simp only [h1, h2, ↓reduceIte, reduceCtorEq] at hEq
    · simp only [h1, h2, ↓reduceIte, Sum.inr.injEq] at hEq
      exact MY.injective hEq
  have hSideX_adv : ∀ i ∈ SideX,
      (∀ cX : CopyX, VX i cX - (priceX cX + x) ≤
        rawOptionVal VX VY i (primChoice i) - adjOptionPrice priceX priceY x (primChoice i)) ∧
      (∀ cY : CopyY, (VY i cY - priceY cY) + g / 2 ≤
        rawOptionVal VX VY i (primChoice i) - adjOptionPrice priceX priceY x (primChoice i)) := by
    intro i hi
    have hprim_val : rawOptionVal VX VY i (primChoice i) -
        adjOptionPrice priceX priceY x (primChoice i) = netMaxVal VX MX priceX i - x := by
      dsimp [primChoice, rawOptionVal, adjOptionPrice, netMaxVal]
      simp only [hi, ↓reduceIte]
      ring
    rw [hprim_val]
    refine ⟨fun cX => by have := hsuppX.2.2 i cX; unfold netMaxVal; linarith, fun cY => ?_⟩
    have hY_le : VY i cY - priceY cY ≤ netMaxVal VY MY priceY i := hsuppY.2.2 i cY
    have hθ_ge : x + g / 2 ≤ netMaxVal VX MX priceX i - netMaxVal VY MY priceY i := by
      dsimp [SideX, x] at hi ⊢
      by_cases hba : b ≤ a
      · simp only [hba, ↓reduceIte] at hi ⊢
        linarith [habove_θ i hi]
      · simp only [hba, ↓reduceIte, Finset.mem_union] at hi ⊢
        rcases hi with hblk | habv
        · linarith [(hon_block i hblk).1]
        · obtain ⟨i₀, hi₀⟩ := hBlock_ne
          have hminmax : S.θ_min_block ≤ S.θ_max_block := by
            linarith [(hon_block i₀ hi₀).1, (hon_block i₀ hi₀).2]
          linarith [habove_θ i habv]
    linarith
  have hSideY_adv : ∀ i ∈ SideY,
      (∀ cY : CopyY, VY i cY - priceY cY ≤
        rawOptionVal VX VY i (primChoice i) - adjOptionPrice priceX priceY x (primChoice i)) ∧
      (∀ cX : CopyX, (VX i cX - (priceX cX + x)) + g / 2 ≤
        rawOptionVal VX VY i (primChoice i) - adjOptionPrice priceX priceY x (primChoice i)) := by
    intro i hi
    have hnotX : i ∉ SideX := Finset.disjoint_right.mp hSide_disj hi
    have hprim_val : rawOptionVal VX VY i (primChoice i) -
        adjOptionPrice priceX priceY x (primChoice i) = netMaxVal VY MY priceY i := by
      dsimp [primChoice, rawOptionVal, adjOptionPrice, netMaxVal]
      simp only [hnotX, ↓reduceIte]
    rw [hprim_val]
    refine ⟨fun cY => hsuppY.2.2 i cY, fun cX => ?_⟩
    have hX_le : VX i cX - priceX cX ≤ netMaxVal VX MX priceX i := hsuppX.2.2 i cX
    have hθ_le : netMaxVal VX MX priceX i - netMaxVal VY MY priceY i ≤ x - g / 2 := by
      dsimp [SideY, x] at hi ⊢
      by_cases hba : b ≤ a
      · simp only [hba, ↓reduceIte, Finset.mem_union] at hi ⊢
        rcases hi with hblk | hblw
        · linarith [(hon_block i hblk).2]
        · obtain ⟨i₀, hi₀⟩ := hBlock_ne
          have hminmax : S.θ_min_block ≤ S.θ_max_block := by
            linarith [(hon_block i₀ hi₀).1, (hon_block i₀ hi₀).2]
          linarith [hbelow_θ i hblw]
      · simp only [hba, ↓reduceIte] at hi ⊢
        linarith [hbelow_θ i hi]
    linarith
  -- Child-side count `> t / 3`.
  have hsum_all : a + b + S.Block.card = p := by
    have h1 : (S.Below ∪ S.Block ∪ S.Above).card = p := by rw [hcov]; simp [p]
    have hd12_3 : Disjoint (S.Below ∪ S.Block) S.Above :=
      Finset.disjoint_union_left.mpr ⟨hd2, hd3⟩
    rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd1] at h1
    dsimp [a, b]; omega
  have hSide_cards : SideX.card + SideY.card = p ∧
      max a b ≤ SideX.card ∧ max a b ≤ SideY.card := by
    have htot : SideX.card + SideY.card = p := by
      rw [← Finset.card_union_of_disjoint hSide_disj, hSide_cov]; simp [p]
    refine ⟨htot, ?_, ?_⟩
    · dsimp [SideX]
      by_cases hba : b ≤ a
      · simp only [hba, ↓reduceIte, max_eq_left hba]; exact le_rfl
      · simp only [hba, ↓reduceIte, Finset.card_union_of_disjoint hd3]
        have hba' : a ≤ b := by omega
        rw [max_eq_right hba']
        dsimp [a, b] at ha_half hb_half hsum_all ⊢; omega
    · dsimp [SideY]
      by_cases hba : b ≤ a
      · simp only [hba, ↓reduceIte, Finset.card_union_of_disjoint hd1.symm, max_eq_left hba]
        dsimp [a, b] at ha_half hb_half hsum_all ⊢; omega
      · simp only [hba, ↓reduceIte]
        have hba' : a ≤ b := by omega
        rw [max_eq_right hba']
  have hC_balance : ∀ (C_pos : Finset Buyer) (r s t : ℕ),
      t - 1 ≤ a + b → (Finset.univ \ C_pos).card ≤ s → r - s ≤ t → 8 * (s + 1) < r →
      (t : ℝ) / 3 < ((SideX ∩ C_pos).card : ℝ) ∧ (t : ℝ) / 3 < ((SideY ∩ C_pos).card : ℝ) := by
    intro C_pos r s t hab_t hout_s hrs_t hr_8s
    have ht_gt : 7 * s + 8 < t := by omega
    have hside_inter : ∀ Side : Finset Buyer, max a b ≤ Side.card →
        (t : ℝ) / 3 < ((Side ∩ C_pos).card : ℝ) := by
      intro Side hSide_ge
      have hdecomp : Side.card = (Side ∩ C_pos).card + (Side \ C_pos).card :=
        (Finset.card_inter_add_card_sdiff Side C_pos).symm
      have hsdiff_le : (Side \ C_pos).card ≤ s :=
        (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ Side) Subset.rfl)).trans hout_s
      have h2max : t - 1 ≤ 2 * max a b := by
        rcases le_total a b with h1 | h1
        · rw [max_eq_right h1]; omega
        · rw [max_eq_left h1]; omega
      have hnat_ineq : t < 3 * (Side ∩ C_pos).card := by omega
      have hreal_ineq : (t : ℝ) < 3 * ((Side ∩ C_pos).card : ℝ) := by exact_mod_cast hnat_ineq
      linarith
    exact ⟨hside_inter SideX hSide_cards.2.1, hside_inter SideY hSide_cards.2.2⟩
  -- Secondary copies construction and `≤ 7 η` raw shortfall.
  have hsec_exists : ∃ secChoice : Buyer → CopyX ⊕ CopyY,
      Function.Injective secChoice ∧
      (∀ i j : Buyer, primChoice i ≠ secChoice j) ∧
      (∀ i ∈ S.Above, ∃ cX, secChoice i = Sum.inl cX) ∧
      (∀ i ∈ S.Below, ∃ cY, secChoice i = Sum.inr cY) ∧
      (∀ (i : Buyer) (c : CopyX ⊕ CopyY),
        rawOptionVal VX VY i c - rawOptionVal VX VY i (secChoice i) ≤ 7 * η) := by
    let unusedX : Finset CopyX := Finset.univ \ (SideX.image MX)
    let unusedY : Finset CopyY := Finset.univ \ (SideY.image MY)
    have huX_card : unusedX.card = SideY.card := by
      have hsub : SideX.image MX ⊆ Finset.univ := Finset.subset_univ _
      have himg : (SideX.image MX).card = SideX.card :=
        Finset.card_image_of_injective _ MX.injective
      dsimp [unusedX]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_univ, hcardX, himg]
      have := hSide_cards.1; dsimp [p] at this; omega
    have huY_card : unusedY.card = SideX.card := by
      have hsub : SideY.image MY ⊆ Finset.univ := Finset.subset_univ _
      have himg : (SideY.image MY).card = SideY.card :=
        Finset.card_image_of_injective _ MY.injective
      dsimp [unusedY]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_univ, hcardY, himg]
      have := hSide_cards.1; dsimp [p] at this; omega
    have ha_le_uX : a ≤ unusedX.card := by
      rw [huX_card]
      exact (le_max_left a b).trans hSide_cards.2.2
    have hb_le_uY : b ≤ unusedY.card := by
      rw [huY_card]
      exact (le_max_right a b).trans hSide_cards.2.1
    let eAbv : S.Above ≃ Fin a := Finset.equivFin S.Above
    let eBlw : S.Below ≃ Fin b := Finset.equivFin S.Below
    let eUX : unusedX ≃ Fin unusedX.card := Finset.equivFin unusedX
    let eUY : unusedY ≃ Fin unusedY.card := Finset.equivFin unusedY
    have hrem_sum : (unusedX.card - a) + (unusedY.card - b) = S.Block.card := by
      have htot := hSide_cards.1
      have h1 := ha_le_uX
      have h2 := hb_le_uY
      rw [huX_card] at h1 ⊢
      rw [huY_card] at h2 ⊢
      omega
    let eBlk : S.Block ≃ Fin S.Block.card := Finset.equivFin S.Block
    let blockCopy : Fin S.Block.card → CopyX ⊕ CopyY := fun k =>
      if hk : k.val < unusedX.card - a then
        Sum.inl (eUX.symm ⟨a + k.val, by omega⟩).1
      else
        Sum.inr (eUY.symm ⟨b + (k.val - (unusedX.card - a)), by have := k.isLt; omega⟩).1
    let secChoice : Buyer → CopyX ⊕ CopyY := fun i =>
      if hA : i ∈ S.Above then
        Sum.inl (eUX.symm ⟨(eAbv ⟨i, hA⟩).val, lt_of_lt_of_le (eAbv ⟨i, hA⟩).isLt ha_le_uX⟩).1
      else if hB : i ∈ S.Below then
        Sum.inr (eUY.symm ⟨(eBlw ⟨i, hB⟩).val, lt_of_lt_of_le (eBlw ⟨i, hB⟩).isLt hb_le_uY⟩).1
      else
        have hBlk : i ∈ S.Block := by
          have hi : i ∈ S.Below ∪ S.Block ∪ S.Above := by rw [hcov]; exact Finset.mem_univ i
          simp only [Finset.mem_union] at hi
          tauto
        blockCopy (eBlk ⟨i, hBlk⟩)
    -- Helper: every `secChoice i` lies in `unusedX` (if `inl`) or `unusedY` (if `inr`).
    have hsec_unused : ∀ i : Buyer,
        (∀ cX, secChoice i = Sum.inl cX → cX ∈ unusedX) ∧
        (∀ cY, secChoice i = Sum.inr cY → cY ∈ unusedY) := by
      intro i
      dsimp [secChoice]
      by_cases hA : i ∈ S.Above
      · simp only [hA, ↓reduceDIte]
        exact ⟨(fun cX hEq => by cases hEq; exact (eUX.symm _).2),
               (fun cY hEq => by cases hEq)⟩
      · simp only [hA, ↓reduceDIte]
        by_cases hB : i ∈ S.Below
        · simp only [hB, ↓reduceDIte]
          exact ⟨(fun cX hEq => by cases hEq),
                 (fun cY hEq => by cases hEq; exact (eUY.symm _).2)⟩
        · simp only [hB, ↓reduceDIte]
          dsimp [blockCopy]
          split_ifs
          · exact ⟨(fun cX hEq => by cases hEq; exact (eUX.symm _).2),
                   (fun cY hEq => by cases hEq)⟩
          · exact ⟨(fun cX hEq => by cases hEq),
                   (fun cY hEq => by cases hEq; exact (eUY.symm _).2)⟩
    have hdisj_prim_sec : ∀ i j : Buyer, primChoice i ≠ secChoice j := by
      intro i j hEq
      dsimp [primChoice] at hEq
      by_cases hiX : i ∈ SideX
      · simp only [hiX, ↓reduceIte] at hEq
        have hmem := (hsec_unused j).1 (MX i) hEq.symm
        have hin : MX i ∈ SideX.image MX := Finset.mem_image_of_mem MX hiX
        exact (Finset.mem_sdiff.mp hmem).2 hin
      · simp only [hiX, ↓reduceIte] at hEq
        have hiY : i ∈ SideY := by
          have : i ∈ SideX ∪ SideY := by rw [hSide_cov]; exact Finset.mem_univ i
          exact (Finset.mem_union.mp this).resolve_left hiX
        have hmem := (hsec_unused j).2 (MY i) hEq.symm
        have hin : MY i ∈ SideY.image MY := Finset.mem_image_of_mem MY hiY
        exact (Finset.mem_sdiff.mp hmem).2 hin
    have hsec_inj : Function.Injective secChoice := by
      have hblock_inj : Function.Injective blockCopy := by
        intro k₁ k₂ hEq
        dsimp [blockCopy] at hEq
        by_cases h1 : k₁.val < unusedX.card - a <;> by_cases h2 : k₂.val < unusedX.card - a
        · simp only [h1, h2, ↓reduceDIte] at hEq
          injection hEq with hEq'
          have hidx := congrArg Fin.val (eUX.symm.injective (Subtype.ext hEq'))
          dsimp at hidx; exact Fin.ext (by omega)
        · simp only [h1, h2, ↓reduceDIte] at hEq; cases hEq
        · simp only [h1, h2, ↓reduceDIte] at hEq; cases hEq
        · simp only [h1, h2, ↓reduceDIte] at hEq
          injection hEq with hEq'
          have hidx := congrArg Fin.val (eUY.symm.injective (Subtype.ext hEq'))
          dsimp at hidx; exact Fin.ext (by omega)
      intro i₁ i₂ hEq
      dsimp [secChoice] at hEq
      by_cases hA1 : i₁ ∈ S.Above <;> by_cases hA2 : i₂ ∈ S.Above
      · simp only [hA1, hA2, ↓reduceDIte] at hEq
        injection hEq with hEq'
        have hidx := congrArg Fin.val (eUX.symm.injective (Subtype.ext hEq'))
        dsimp at hidx
        exact congrArg Subtype.val (eAbv.injective (Fin.ext hidx))
      · simp only [hA1, hA2, ↓reduceDIte] at hEq
        by_cases hB2 : i₂ ∈ S.Below
        · simp only [hB2, ↓reduceDIte] at hEq; cases hEq
        · simp only [hB2, ↓reduceDIte] at hEq
          have hBlk2 : i₂ ∈ S.Block := by
            have hi : i₂ ∈ S.Below ∪ S.Block ∪ S.Above := by rw [hcov]; exact Finset.mem_univ i₂
            simp only [Finset.mem_union] at hi; tauto
          dsimp [blockCopy] at hEq
          by_cases hk2 : (eBlk ⟨i₂, hBlk2⟩).val < unusedX.card - a
          · simp only [hk2, ↓reduceDIte] at hEq
            injection hEq with hEq'
            have hidx := congrArg Fin.val (eUX.symm.injective (Subtype.ext hEq'))
            dsimp at hidx
            have := (eAbv ⟨i₁, hA1⟩).isLt
            omega
          · simp only [hk2, ↓reduceDIte] at hEq; cases hEq
      · simp only [hA1, hA2, ↓reduceDIte] at hEq
        by_cases hB1 : i₁ ∈ S.Below
        · simp only [hB1, ↓reduceDIte] at hEq; cases hEq
        · simp only [hB1, ↓reduceDIte] at hEq
          have hBlk1 : i₁ ∈ S.Block := by
            have hi : i₁ ∈ S.Below ∪ S.Block ∪ S.Above := by rw [hcov]; exact Finset.mem_univ i₁
            simp only [Finset.mem_union] at hi; tauto
          dsimp [blockCopy] at hEq
          by_cases hk1 : (eBlk ⟨i₁, hBlk1⟩).val < unusedX.card - a
          · simp only [hk1, ↓reduceDIte] at hEq
            injection hEq with hEq'
            have hidx := congrArg Fin.val (eUX.symm.injective (Subtype.ext hEq'))
            dsimp at hidx
            have := (eAbv ⟨i₂, hA2⟩).isLt
            omega
          · simp only [hk1, ↓reduceDIte] at hEq; cases hEq
      · simp only [hA1, hA2, ↓reduceDIte] at hEq
        by_cases hB1 : i₁ ∈ S.Below <;> by_cases hB2 : i₂ ∈ S.Below
        · simp only [hB1, hB2, ↓reduceDIte] at hEq
          injection hEq with hEq'
          have hidx := congrArg Fin.val (eUY.symm.injective (Subtype.ext hEq'))
          dsimp at hidx
          exact congrArg Subtype.val (eBlw.injective (Fin.ext hidx))
        · simp only [hB1, hB2, ↓reduceDIte] at hEq
          have hBlk2 : i₂ ∈ S.Block := by
            have hi : i₂ ∈ S.Below ∪ S.Block ∪ S.Above := by rw [hcov]; exact Finset.mem_univ i₂
            simp only [Finset.mem_union] at hi; tauto
          dsimp [blockCopy] at hEq
          by_cases hk2 : (eBlk ⟨i₂, hBlk2⟩).val < unusedX.card - a
          · simp only [hk2, ↓reduceDIte] at hEq; cases hEq
          · simp only [hk2, ↓reduceDIte] at hEq
            injection hEq with hEq'
            have hidx := congrArg Fin.val (eUY.symm.injective (Subtype.ext hEq'))
            dsimp at hidx
            have := (eBlw ⟨i₁, hB1⟩).isLt
            omega
        · simp only [hB1, hB2, ↓reduceDIte] at hEq
          have hBlk1 : i₁ ∈ S.Block := by
            have hi : i₁ ∈ S.Below ∪ S.Block ∪ S.Above := by rw [hcov]; exact Finset.mem_univ i₁
            simp only [Finset.mem_union] at hi; tauto
          dsimp [blockCopy] at hEq
          by_cases hk1 : (eBlk ⟨i₁, hBlk1⟩).val < unusedX.card - a
          · simp only [hk1, ↓reduceDIte] at hEq; cases hEq
          · simp only [hk1, ↓reduceDIte] at hEq
            injection hEq with hEq'
            have hidx := congrArg Fin.val (eUY.symm.injective (Subtype.ext hEq'))
            dsimp at hidx
            have := (eBlw ⟨i₂, hB2⟩).isLt
            omega
        · simp only [hB1, hB2, ↓reduceDIte] at hEq
          exact congrArg Subtype.val (eBlk.injective (hblock_inj hEq))
    have hsec_abv : ∀ i ∈ S.Above, ∃ cX, secChoice i = Sum.inl cX := by
      intro i hi; dsimp [secChoice]; simp only [hi, ↓reduceDIte]; exact ⟨_, rfl⟩
    have hsec_blw : ∀ i ∈ S.Below, ∃ cY, secChoice i = Sum.inr cY := by
      intro i hi
      have hnotA : i ∉ S.Above := Finset.disjoint_left.mp hd2 hi
      dsimp [secChoice]; simp only [hnotA, hi, ↓reduceDIte]; exact ⟨_, rfl⟩
    -- Raw second-piece shortfall `≤ 7 η` (Section B.4, lines 1801–1804).
    have hsec_shortfall : ∀ (i : Buyer) (c : CopyX ⊕ CopyY),
        rawOptionVal VX VY i c - rawOptionVal VX VY i (secChoice i) ≤ 7 * η := by
      intro i c
      let Mstar : ℝ := max (netMaxVal VX MX priceX i) (netMaxVal VY MY priceY i)
      -- Every copy in `CopyX ⊕ CopyY` has raw value `≤ Mstar + 2 η`.
      have hraw_ub : rawOptionVal VX VY i c ≤ Mstar + 2 * η := by
        rcases c with cX | cY
        · dsimp [rawOptionVal]
          have h1 := (abs_le.mp (hrawX_prox i cX).2).2
          have h2 : netMaxVal VX MX priceX i ≤ Mstar := le_max_left _ _
          linarith
        · dsimp [rawOptionVal]
          have h1 := (abs_le.mp (hrawY_prox i cY).2).2
          have h2 : netMaxVal VY MY priceY i ≤ Mstar := le_max_right _ _
          linarith
      -- Own secondary copy has raw value `≥ Mstar - 5 η`.
      have hsec_lb : Mstar - 5 * η ≤ rawOptionVal VX VY i (secChoice i) := by
        by_cases hA : i ∈ S.Above
        · obtain ⟨cX₂, hcX₂⟩ := hsec_abv i hA
          rw [hcX₂]; dsimp [rawOptionVal]
          have hprox := (abs_le.mp (hrawX_prox i cX₂).2).1
          have hθ_gt : -3 * η ≤ netMaxVal VX MX priceX i - netMaxVal VY MY priceY i := by
            have := habove_θ i hA
            have := (abs_le.mp hθmax_abs).1
            linarith
          have hnet_lb : Mstar - 3 * η ≤ netMaxVal VX MX priceX i := by
            dsimp [Mstar]
            rcases max_cases (netMaxVal VX MX priceX i) (netMaxVal VY MY priceY i) with
              ⟨hEq, _⟩ | ⟨hEq, _⟩ <;> linarith
          linarith
        · by_cases hB : i ∈ S.Below
          · obtain ⟨cY₂, hcY₂⟩ := hsec_blw i hB
            rw [hcY₂]; dsimp [rawOptionVal]
            have hprox := (abs_le.mp (hrawY_prox i cY₂).2).1
            have hθ_lt : netMaxVal VX MX priceX i - netMaxVal VY MY priceY i ≤ 3 * η := by
              have := hbelow_θ i hB
              have := (abs_le.mp hθmin_abs).2
              linarith
            have hnet_lb : Mstar - 3 * η ≤ netMaxVal VY MY priceY i := by
              dsimp [Mstar]
              rcases max_cases (netMaxVal VX MX priceX i) (netMaxVal VY MY priceY i) with
                ⟨hEq, _⟩ | ⟨hEq, _⟩ <;> linarith
            linarith
          · have hBlk : i ∈ S.Block := by
              have hi : i ∈ S.Below ∪ S.Block ∪ S.Above := by rw [hcov]; exact Finset.mem_univ i
              simp only [Finset.mem_union] at hi; tauto
            have hθ_blk := abs_le.mp (hblock_3eta i hBlk)
            rcases hsec_eq : secChoice i with cX₂ | cY₂
            · dsimp [rawOptionVal]
              have hprox := (abs_le.mp (hrawX_prox i cX₂).2).1
              have hnet_lb : Mstar - 3 * η ≤ netMaxVal VX MX priceX i := by
                dsimp [Mstar]
                rcases max_cases (netMaxVal VX MX priceX i) (netMaxVal VY MY priceY i) with
                  ⟨hEq, _⟩ | ⟨hEq, _⟩ <;> linarith
              linarith
            · dsimp [rawOptionVal]
              have hprox := (abs_le.mp (hrawY_prox i cY₂).2).1
              have hnet_lb : Mstar - 3 * η ≤ netMaxVal VY MY priceY i := by
                dsimp [Mstar]
                rcases max_cases (netMaxVal VX MX priceX i) (netMaxVal VY MY priceY i) with
                  ⟨hEq, _⟩ | ⟨hEq, _⟩ <;> linarith
              linarith
      linarith
    exact ⟨secChoice, hsec_inj, hdisj_prim_sec, hsec_abv, hsec_blw, hsec_shortfall⟩
  exact ⟨hx_abs, hadj_range, hSide_disj, hSide_cov, hprim_inj,
    hSideX_adv, hSideY_adv, hC_balance, hsec_exists⟩

/-- **Post-rematch combined subsidies, within-part shortfalls `≤ (9 k + 6) η`, cross-family
advantage `≥ g / 2`, and physical outside margins `> 18 γ₀`**
(Section B.4, lines 1806–1815). -/
theorem post_rematch_combined_subsidy_and_margin_bounds
    {BuyerP TitleP : Type*} [Fintype BuyerP] [DecidableEq BuyerP] [Nonempty TitleP]
    [Fintype TitleP] [DecidableEq TitleP]
    {k : ℕ}
    (G : BipOpenGraph BuyerP TitleP)
    (baseVal : BuyerP → TitleP → ℝ)
    (secVal : BuyerP → TitleP → ℝ)
    (primVal : BuyerP → TitleP → ℝ)
    (adjPrimPrice : TitleP → ℝ)
    (M₀ M : BuyerP ≃ TitleP)
    (sub_base : TitleP → ℝ)
    (sideOf : BuyerP → Bool)
    {γ₀ η g : ℝ} (_hη : 0 ≤ η)
    (hbase_shortfall : ∀ i l, (i, l) ∈ G.edges → baseVal i l - baseVal i (M₀ i) ≤ 2 * η)
    (hsec_shortfall : ∀ i l₁ l₂, secVal i l₁ - secVal i l₂ ≤ 7 * η)
    (hsub_base_bdd : ∀ l : TitleP, sub_base l ∈ Set.Icc (0 : ℝ) (9 * (k : ℝ) * η))
    (hsub_base_supp : G.IsSupportingSubsidy (fun i l => baseVal i l + secVal i l) M sub_base)
    (hrematch_loss : ∀ i : BuyerP,
      (baseVal i (M₀ i) + secVal i (M₀ i)) - (baseVal i (M i) + secVal i (M i)) ≤
        9 * (k : ℝ) * η)
    (hadj_range : ∀ l₁ l₂ : TitleP, |adjPrimPrice l₁ - adjPrimPrice l₂| ≤ 6 * η)
    (hprim_same : ∀ i j : BuyerP,
      (primVal i (M j) - adjPrimPrice (M j)) ≤ (primVal i (M i) - adjPrimPrice (M i)))
    (hprim_cross : ∀ i j : BuyerP, sideOf i ≠ sideOf j →
      (primVal i (M j) - adjPrimPrice (M j)) + g / 2 ≤ (primVal i (M i) - adjPrimPrice (M i))) :
    let augBase : BuyerP → TitleP → ℝ := fun i l => baseVal i l + secVal i l
    let fullScore : BuyerP → TitleP → ℝ := fun i l => augBase i l + primVal i l
    let rawSub : TitleP → ℝ := fun l => sub_base l - adjPrimPrice l
    let minRaw : ℝ := Finset.univ.inf' Finset.univ_nonempty rawSub
    let combSub : TitleP → ℝ := fun l => rawSub l - minRaw
    let R_sub : ℝ := (9 * (k : ℝ) + 6) * η
    (∀ i l, (i, l) ∈ G.edges → augBase i l - augBase i (M₀ i) ≤ 9 * η) ∧
    (∃ l₀ : TitleP, combSub l₀ = 0) ∧
    (∀ l : TitleP, combSub l ∈ Set.Icc (0 : ℝ) R_sub) ∧
    G.IsSupportingSubsidy fullScore M combSub ∧
    (∀ i l, (i, l) ∈ G.edges → fullScore i l - fullScore i (M i) ≤ R_sub) ∧
    (∀ i j : BuyerP, (i, M j) ∈ G.edges → sideOf i ≠ sideOf j →
      (fullScore i (M j) + combSub (M j)) + g / 2 ≤ fullScore i (M i) + combSub (M i)) ∧
    (∀ (i : BuyerP) (outBase outSec outPrim : ℝ),
      20 * γ₀ - 2 * η ≤ baseVal i (M₀ i) - outBase →
      outSec - secVal i (M₀ i) ≤ 7 * η →
      outPrim - primVal i (M i) ≤ 6 * η →
      20 * γ₀ - (9 * (k : ℝ) + 15) * η ≤
        fullScore i (M i) - (outBase + outSec + outPrim)) := by
  intro augBase fullScore rawSub minRaw combSub R_sub
  have haug_pre : ∀ i l, (i, l) ∈ G.edges → augBase i l - augBase i (M₀ i) ≤ 9 * η := by
    intro i l hl
    have h1 := hbase_shortfall i l hl
    have h2 := hsec_shortfall i l (M₀ i)
    dsimp [augBase]; linarith
  obtain ⟨l₀, _, hl₀_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty rawSub
  have hcomb_zero : ∃ l₀ : TitleP, combSub l₀ = 0 := ⟨l₀, by dsimp [combSub, minRaw]; linarith⟩
  have hcomb_bdd : ∀ l : TitleP, combSub l ∈ Set.Icc (0 : ℝ) R_sub := by
    intro l
    have hlow : minRaw ≤ rawSub l := Finset.inf'_le rawSub (Finset.mem_univ l)
    have hhigh : rawSub l - minRaw ≤ R_sub := by
      dsimp [minRaw, rawSub, R_sub]
      rw [hl₀_eq]
      dsimp [rawSub]
      rcases hsub_base_bdd l with ⟨_, hu_l⟩
      rcases hsub_base_bdd l₀ with ⟨hl_0, _⟩
      have hadj := (abs_le.mp (hadj_range l₀ l)).2
      linarith
    exact ⟨by dsimp [combSub]; linarith, hhigh⟩
  have hcomb_supp : G.IsSupportingSubsidy fullScore M combSub := by
    refine ⟨fun l => (hcomb_bdd l).1, fun i l hl => ?_⟩
    let j : BuyerP := M.symm l
    have hMj : M j = l := M.apply_symm_apply l
    rw [← hMj] at hl ⊢
    have h1 := hsub_base_supp.2 i (M j) hl
    have h2 := hprim_same i j
    dsimp [fullScore, augBase, combSub, rawSub] at h1 ⊢
    linarith
  have hwithin_sf : ∀ i l, (i, l) ∈ G.edges → fullScore i l - fullScore i (M i) ≤ R_sub := by
    intro i l hl
    have hsupp_il := hcomb_supp.2 i l hl
    have hc_nn := (hcomb_bdd l).1
    have hc_ub := (hcomb_bdd (M i)).2
    linarith
  have hcross_lead : ∀ i j : BuyerP, (i, M j) ∈ G.edges → sideOf i ≠ sideOf j →
      (fullScore i (M j) + combSub (M j)) + g / 2 ≤ fullScore i (M i) + combSub (M i) := by
    intro i j hl hne
    have h1 := hsub_base_supp.2 i (M j) hl
    have h2 := hprim_cross i j hne
    dsimp [fullScore, augBase, combSub, rawSub] at h1 ⊢
    linarith
  have hout_margin : ∀ (i : BuyerP) (outBase outSec outPrim : ℝ),
      20 * γ₀ - 2 * η ≤ baseVal i (M₀ i) - outBase →
      outSec - secVal i (M₀ i) ≤ 7 * η →
      outPrim - primVal i (M i) ≤ 6 * η →
      20 * γ₀ - (9 * (k : ℝ) + 15) * η ≤
        fullScore i (M i) - (outBase + outSec + outPrim) := by
    intro i outBase outSec outPrim hb_m hs_m hp_m
    have hloss := hrematch_loss i
    dsimp [fullScore, augBase]
    linarith
  exact ⟨haug_pre, hcomb_zero, hcomb_bdd, hcomb_supp, hwithin_sf, hcross_lead, hout_margin⟩

/-- Parameter bundle of Section B.4 (lines 1698–1709 & 1783 & 1812–1827). -/
structure SectionB4Params where
  k : ℕ
  p : ℕ
  k_C : ℕ
  L₀ : ℕ
  a₀ : ℕ
  T₀ : ℕ
  D₀ : ℕ
  β : ℝ

namespace SectionB4Params

/-- Polynomial base `P₀ = L₀ (k + 2)`. -/
def P₀ (P : SectionB4Params) : ℕ := P.L₀ * (P.k + 2)

/-- Child polynomial base `P_C = L₀ (|C| + 2)`. -/
def P_C (P : SectionB4Params) : ℕ := P.L₀ * (P.k_C + 2)

/-- Scale factor `Λ = P₀^{-D₀}`. -/
noncomputable def Λ (P : SectionB4Params) : ℝ := (((P.P₀ : ℝ) ^ P.D₀))⁻¹

/-- Child scale factor `Λ_C = P_C^{-D₀}`. -/
noncomputable def Λ_C (P : SectionB4Params) : ℝ := (((P.P_C : ℝ) ^ P.D₀))⁻¹

/-- Part bank rate `γ₀ = β / P₀^3`. -/
noncomputable def γ₀ (P : SectionB4Params) : ℝ := P.β / ((P.P₀ : ℝ) ^ 3)

/-- Ordinary rounding accuracy `η = Λ^{10} γ₀`. -/
noncomputable def η (P : SectionB4Params) : ℝ := P.Λ ^ 10 * P.γ₀

/-- Designated rounding accuracy `δ = Λ^5 η`. -/
noncomputable def δ (P : SectionB4Params) : ℝ := P.Λ ^ 5 * P.η

/-- Grid separating gap `d = η / P₀^{a₀ + 7}`. -/
noncomputable def d (P : SectionB4Params) : ℝ := P.η / ((P.P₀ : ℝ) ^ (P.a₀ + 7))

/-- Median-block gap threshold `g = Λ d / (8 p)`. -/
noncomputable def g (P : SectionB4Params) : ℝ := P.Λ * P.d / (8 * (P.p : ℝ))

/-- Combined subsidy and within-part shortfall bound `R = (9 k + 6) η`. -/
noncomputable def R (P : SectionB4Params) : ℝ := (9 * (P.k : ℝ) + 6) * P.η

/-- Child entrance parameter `τ_{|C|} = (1000 |C|)^{-12}`. -/
noncomputable def τ_C (P : SectionB4Params) : ℝ := ((1000 * (P.k_C : ℝ)) ^ 12)⁻¹

/-- Well-formedness conditions of Section B.4 (`L₀ ≥ 10`, `D₀ ≥ a₀ + 13`, `D₀ ≥ T₀ + 9`,
`|C| > k / 2`, `1 ≤ p ≤ k`, `β > 0`). -/
structure Valid (P : SectionB4Params) : Prop where
  hk : 1 ≤ P.k
  hp_pos : 1 ≤ P.p
  hp_le : P.p ≤ P.k
  hkC_half : P.k < 2 * P.k_C
  hkC_le : P.k_C ≤ P.k
  hL₀ : 10 ≤ P.L₀
  hD₀_a : P.a₀ + 13 ≤ P.D₀
  hD₀_T : P.T₀ + 9 ≤ P.D₀
  hβ : 0 < P.β

end SectionB4Params

/-- **Prescribed child-division parameter and unit-change theorem** (Section B.4, lines 1816–1828):
Under `P.Valid` (with `|C| = k_C > k / 2`):
1. The median-block and outside-margin conditions hold automatically:
   `p * g ≤ η`, `p * g < Λ * d / 2 - 4 * δ`, and `20 * γ₀ - (9 k + 15) η > 18 * γ₀`.
2. Constant child bank rates `combSub l / γ₀` spend `< 1 / 4` (`k * R / γ₀ < 1 / 4`), leaving
   constant spare `> 3 / 4`.
3. For any child bank valuations `z_i ∈ [γ₀ - η, γ₀ + η]`, `z_i > 0` and the unit-change error is
   at most `R * η / (γ₀ * (γ₀ - η)) ≤ 20 * k^2 * Λ^{20} ≤ τ_{|C|} * Λ^{15}`.
4. `d > Λ * η`, `g / (2 * z_i) > Λ^{12} / (32 * p)`, and after subtracting the unit-change error
   the cross-side advantage exceeds `4 * Λ^{15}`.
5. The actual pre-grant child shortfall satisfies `R / (γ₀ - η) ≤ (1000 * k_C)^{-T₀}`.
6. The prescribed division parameter `Λ^{15}` satisfies `Λ^{15} ≥ Λ_C^{30}`! -/
theorem prescribed_child_division_bounds
    (P : SectionB4Params) (hv : P.Valid) :
    ((P.p : ℝ) * P.g ≤ P.η) ∧
    ((P.p : ℝ) * P.g < P.Λ * P.d / 2 - 4 * P.δ) ∧
    (18 * P.γ₀ < 20 * P.γ₀ - (9 * (P.k : ℝ) + 15) * P.η) ∧
    ((P.k : ℝ) * P.R / P.γ₀ < 1 / 4) ∧
    (0 < P.γ₀ - P.η) ∧
    (P.R * P.η / (P.γ₀ * (P.γ₀ - P.η)) ≤ 20 * ((P.k : ℝ) ^ 2) * (P.Λ ^ 20)) ∧
    (20 * ((P.k : ℝ) ^ 2) * (P.Λ ^ 20) ≤ P.τ_C * (P.Λ ^ 15)) ∧
    (P.Λ * P.η < P.d) ∧
    (∀ z_i ∈ Set.Icc (P.γ₀ - P.η) (P.γ₀ + P.η),
      P.Λ ^ 12 / (32 * (P.p : ℝ)) < P.g / (2 * z_i) ∧
      4 * (P.Λ ^ 15) < P.g / (2 * z_i) - P.R * P.η / (P.γ₀ * (P.γ₀ - P.η))) ∧
    (∀ (s₁ s₂ z_i : ℝ),
      s₁ ∈ Set.Icc (0 : ℝ) P.R → s₂ ∈ Set.Icc (0 : ℝ) P.R →
      z_i ∈ Set.Icc (P.γ₀ - P.η) (P.γ₀ + P.η) →
      |(s₁ - s₂) * (1 / P.γ₀ - 1 / z_i)| ≤ P.R * P.η / (P.γ₀ * (P.γ₀ - P.η))) ∧
    (P.R / (P.γ₀ - P.η) ≤ (((1000 * (P.k_C : ℝ)) ^ P.T₀))⁻¹) ∧
    (P.Λ_C ^ 30 ≤ P.Λ ^ 15) := by
  rcases hv with ⟨hk, hp_pos, hp_le, hkC_half, hkC_le, hL₀, hD₀_a, hD₀_T, hβ⟩
  have hkC_pos : 1 ≤ P.k_C := by omega
  have hD₀_ge13 : 13 ≤ P.D₀ := by omega
  have hP₀_ge30 : 30 ≤ P.P₀ := by
    unfold SectionB4Params.P₀
    calc
      30 = 10 * 3 := by norm_num
      _ ≤ P.L₀ * (P.k + 2) := Nat.mul_le_mul hL₀ (by omega)
  have hP₀_real_ge30 : (30 : ℝ) ≤ (P.P₀ : ℝ) := by exact_mod_cast hP₀_ge30
  have hP₀_pos : (0 : ℝ) < (P.P₀ : ℝ) := by linarith
  have hP₀_ge1 : (1 : ℝ) ≤ (P.P₀ : ℝ) := by linarith
  have h10k2_le_P₀ : 10 * ((P.k + 2 : ℕ) : ℝ) ≤ (P.P₀ : ℝ) := by
    have : 10 * (P.k + 2) ≤ P.P₀ := Nat.mul_le_mul_right (P.k + 2) hL₀
    exact_mod_cast this
  have hΛ_pos : 0 < P.Λ := by unfold SectionB4Params.Λ; positivity
  have hΛ_lt_inv30 : P.Λ < 1 / 30 := by
    unfold SectionB4Params.Λ
    have hPD : (30 : ℝ) < (P.P₀ : ℝ) ^ P.D₀ := by
      calc
        (30 : ℝ) < (30 : ℝ) ^ 2 := by norm_num
        _ ≤ (P.P₀ : ℝ) ^ 2 := by gcongr
        _ ≤ (P.P₀ : ℝ) ^ P.D₀ := pow_le_pow_right₀ hP₀_ge1 (by omega)
    rw [inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hPD
  have hΛ_le_half : P.Λ ≤ 1 / 2 := by linarith
  have hΛ10_lt_quarter : P.Λ ^ 10 < 1 / 4 := by
    calc
      P.Λ ^ 10 ≤ (1 / 2 : ℝ) ^ 10 := by gcongr
      _ < 1 / 4 := by norm_num
  have hγ₀_pos : 0 < P.γ₀ := by unfold SectionB4Params.γ₀; positivity
  have hη_pos : 0 < P.η := by unfold SectionB4Params.η; positivity
  have hd_pos : 0 < P.d := by unfold SectionB4Params.d; positivity
  have hp_real_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast hp_pos
  have hk_real_pos : (0 : ℝ) < (P.k : ℝ) := by exact_mod_cast hk
  have hk_real_ge1 : (1 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast hk
  have hp_le_k_real : (P.p : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast hp_le
  -- `d > Λ η`.
  have hd_gt_Λη : P.Λ * P.η < P.d := by
    unfold SectionB4Params.d SectionB4Params.Λ
    have hpow_lt : (P.P₀ : ℝ) ^ (P.a₀ + 7) < (P.P₀ : ℝ) ^ P.D₀ :=
      pow_lt_pow_right₀ (by linarith) (by omega)
    rw [inv_mul_eq_div]
    exact div_lt_div_of_pos_left hη_pos (by positivity) hpow_lt
  -- 1a. `p * g ≤ η`.
  have hpg_eq : (P.p : ℝ) * P.g = P.Λ * P.d / 8 := by
    unfold SectionB4Params.g
    have hp_ne : (P.p : ℝ) ≠ 0 := hp_real_pos.ne'
    field_simp
  have hd_le_η : P.d ≤ P.η := by
    unfold SectionB4Params.d
    exact div_le_self hη_pos.le (one_le_pow₀ hP₀_ge1)
  have hpg_le_η : (P.p : ℝ) * P.g ≤ P.η := by
    rw [hpg_eq]
    have hLd_le : P.Λ * P.d ≤ (1 / 2 : ℝ) * P.η :=
      mul_le_mul hΛ_le_half hd_le_η hd_pos.le (by norm_num)
    linarith
  -- 1b. `p * g < Λ * d / 2 - 4 * δ`.
  have hpg_lt_des : (P.p : ℝ) * P.g < P.Λ * P.d / 2 - 4 * P.δ := by
    have hδ_eq : P.δ = (P.Λ ^ 3) * (P.Λ * (P.Λ * P.η)) := by
      unfold SectionB4Params.δ; ring
    have hΛ3_le : P.Λ ^ 3 ≤ (1 / 30 : ℝ) ^ 3 := by gcongr
    have hδ_lt : 4 * P.δ < 3 * P.Λ * P.d / 8 := by
      have h0 : P.Λ * (P.Λ * P.η) < P.Λ * P.d := mul_lt_mul_of_pos_left hd_gt_Λη hΛ_pos
      have h1 : P.δ < (P.Λ ^ 3) * (P.Λ * P.d) := by
        rw [hδ_eq]
        exact mul_lt_mul_of_pos_left h0 (by positivity)
      have h2 : (P.Λ ^ 3) * (P.Λ * P.d) ≤ ((1 / 30 : ℝ) ^ 3) * (P.Λ * P.d) :=
        mul_le_mul_of_nonneg_right hΛ3_le (by positivity)
      have h3 : ((1 / 30 : ℝ) ^ 3) * (P.Λ * P.d) < (3 / 32 : ℝ) * (P.Λ * P.d) :=
        mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      linarith
    linarith
  -- Helper: `k * (9 * k + 15) * Λ^10 < 1 / 4`.
  have hk2_ge1 : (1 : ℝ) ≤ ((P.k + 2 : ℕ) : ℝ) := by
    have : 1 ≤ P.k + 2 := by omega
    exact_mod_cast this
  have hk_le_k2 : (P.k : ℝ) ≤ ((P.k + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : P.k ≤ P.k + 2)
  have hkC_le_k2 : (P.k_C : ℝ) ≤ ((P.k + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : P.k_C ≤ P.k + 2)
  have hk_Λ10_lt_quarter : (P.k : ℝ) * (9 * (P.k : ℝ) + 15) * (P.Λ ^ 10) < 1 / 4 := by
    have hnum_le : (P.k : ℝ) * (9 * (P.k : ℝ) + 15) ≤ 15 * (((P.k + 2 : ℕ) : ℝ) ^ 2) := by
      have h9k : 9 * (P.k : ℝ) + 15 ≤ 15 * ((P.k + 2 : ℕ) : ℝ) := by push_cast; linarith
      calc
        (P.k : ℝ) * (9 * (P.k : ℝ) + 15)
          ≤ ((P.k + 2 : ℕ) : ℝ) * (15 * ((P.k + 2 : ℕ) : ℝ)) :=
            mul_le_mul hk_le_k2 h9k (by positivity) (by positivity)
        _ = 15 * (((P.k + 2 : ℕ) : ℝ) ^ 2) := by ring
    have hden_gt : 60 * (((P.k + 2 : ℕ) : ℝ) ^ 2) < (P.P₀ : ℝ) ^ (10 * P.D₀) := by
      have hk2_sq_pos : 0 < (((P.k + 2 : ℕ) : ℝ) ^ 2) := by positivity
      calc
        60 * (((P.k + 2 : ℕ) : ℝ) ^ 2)
          < 100 * (((P.k + 2 : ℕ) : ℝ) ^ 2) := by linarith
        _ = (10 * ((P.k + 2 : ℕ) : ℝ)) ^ 2 := by ring
        _ ≤ (P.P₀ : ℝ) ^ 2 := by gcongr
        _ ≤ (P.P₀ : ℝ) ^ (10 * P.D₀) := pow_le_pow_right₀ hP₀_ge1 (by omega)
    have hΛ10_eq : P.Λ ^ 10 = (((P.P₀ : ℝ) ^ (10 * P.D₀)))⁻¹ := by
      unfold SectionB4Params.Λ
      rw [inv_pow, ← pow_mul, mul_comm]
    rw [hΛ10_eq, mul_inv_lt_iff₀ (by positivity)]
    linarith
  -- 1c. `18 * γ₀ < 20 * γ₀ - (9 * k + 15) * η`.
  have hout_gt_18 : 18 * P.γ₀ < 20 * P.γ₀ - (9 * (P.k : ℝ) + 15) * P.η := by
    have h1 : (9 * (P.k : ℝ) + 15) * (P.Λ ^ 10) ≤
        (P.k : ℝ) * (9 * (P.k : ℝ) + 15) * (P.Λ ^ 10) := by
      have : 1 * ((9 * (P.k : ℝ) + 15) * (P.Λ ^ 10)) ≤
          (P.k : ℝ) * ((9 * (P.k : ℝ) + 15) * (P.Λ ^ 10)) :=
        mul_le_mul_of_nonneg_right hk_real_ge1 (by positivity)
      linarith
    have h2 : (9 * (P.k : ℝ) + 15) * P.η < (1 / 4 : ℝ) * P.γ₀ := by
      unfold SectionB4Params.η
      have : (9 * (P.k : ℝ) + 15) * (P.Λ ^ 10 * P.γ₀) =
          ((9 * (P.k : ℝ) + 15) * (P.Λ ^ 10)) * P.γ₀ := by ring
      rw [this]
      exact mul_lt_mul_of_pos_right (lt_of_le_of_lt h1 hk_Λ10_lt_quarter) hγ₀_pos
    linarith
  -- 2. `k * R / γ₀ < 1 / 4`.
  have hkR_lt_quarter : (P.k : ℝ) * P.R / P.γ₀ < 1 / 4 := by
    have hEq : (P.k : ℝ) * P.R / P.γ₀ = (P.k : ℝ) * (9 * (P.k : ℝ) + 6) * (P.Λ ^ 10) := by
      unfold SectionB4Params.R SectionB4Params.η
      have hγ_ne : P.γ₀ ≠ 0 := hγ₀_pos.ne'
      field_simp
    rw [hEq]
    have hle : (P.k : ℝ) * (9 * (P.k : ℝ) + 6) * (P.Λ ^ 10) ≤
        (P.k : ℝ) * (9 * (P.k : ℝ) + 15) * (P.Λ ^ 10) := by
      have hsub : (P.k : ℝ) * (9 * (P.k : ℝ) + 6) ≤ (P.k : ℝ) * (9 * (P.k : ℝ) + 15) :=
        mul_le_mul_of_nonneg_left (by linarith) hk_real_pos.le
      exact mul_le_mul_of_nonneg_right hsub (by positivity)
    exact lt_of_le_of_lt hle hk_Λ10_lt_quarter
  -- 3a. `0 < γ₀ - η` and `R * η / (γ₀ * (γ₀ - η)) ≤ 20 * k^2 * Λ^20`.
  have hγ_sub_η_ge : (3 / 4 : ℝ) * P.γ₀ ≤ P.γ₀ - P.η := by
    unfold SectionB4Params.η
    have : P.Λ ^ 10 * P.γ₀ ≤ (1 / 4 : ℝ) * P.γ₀ :=
      mul_le_mul_of_nonneg_right hΛ10_lt_quarter.le hγ₀_pos.le
    linarith
  have hγ_sub_η_pos : 0 < P.γ₀ - P.η := by linarith
  have h9k6_le : 9 * (P.k : ℝ) + 6 ≤ 15 * ((P.k : ℝ) ^ 2) := by
    have hk_sq : (P.k : ℝ) ≤ (P.k : ℝ) ^ 2 := le_self_pow₀ hk_real_ge1 (by norm_num)
    have h1_sq : (1 : ℝ) ≤ (P.k : ℝ) ^ 2 := one_le_pow₀ hk_real_ge1
    linarith
  have hR_div_γ_sub : P.R / (P.γ₀ - P.η) ≤ 20 * ((P.k : ℝ) ^ 2) * (P.Λ ^ 10) := by
    have hR_le : P.R ≤ 15 * ((P.k : ℝ) ^ 2) * (P.Λ ^ 10) * P.γ₀ := by
      unfold SectionB4Params.R SectionB4Params.η
      have h1 : (9 * (P.k : ℝ) + 6) * (P.Λ ^ 10 * P.γ₀) =
          (9 * (P.k : ℝ) + 6) * ((P.Λ ^ 10) * P.γ₀) := by ring
      rw [h1]
      have := mul_le_mul_of_nonneg_right h9k6_le (show 0 ≤ P.Λ ^ 10 * P.γ₀ by positivity)
      linarith
    calc
      P.R / (P.γ₀ - P.η)
        ≤ (15 * ((P.k : ℝ) ^ 2) * (P.Λ ^ 10) * P.γ₀) / ((3 / 4 : ℝ) * P.γ₀) :=
          div_le_div₀ (by positivity) hR_le (by positivity) hγ_sub_η_ge
      _ = 20 * ((P.k : ℝ) ^ 2) * (P.Λ ^ 10) := by
          have hγ_ne : P.γ₀ ≠ 0 := hγ₀_pos.ne'
          field_simp
          ring
  have hunit_err_le_20 : P.R * P.η / (P.γ₀ * (P.γ₀ - P.η)) ≤
      20 * ((P.k : ℝ) ^ 2) * (P.Λ ^ 20) := by
    have hEq : P.R * P.η / (P.γ₀ * (P.γ₀ - P.η)) = (P.R / (P.γ₀ - P.η)) * (P.Λ ^ 10) := by
      unfold SectionB4Params.η
      have hγ_ne : P.γ₀ ≠ 0 := hγ₀_pos.ne'
      have hsub_ne : P.γ₀ - P.Λ ^ 10 * P.γ₀ ≠ 0 := hγ_sub_η_pos.ne'
      field_simp
    rw [hEq]
    calc
      (P.R / (P.γ₀ - P.η)) * (P.Λ ^ 10)
        ≤ (20 * ((P.k : ℝ) ^ 2) * (P.Λ ^ 10)) * (P.Λ ^ 10) :=
          mul_le_mul_of_nonneg_right hR_div_γ_sub (by positivity)
      _ = 20 * ((P.k : ℝ) ^ 2) * (P.Λ ^ 20) := by ring
  -- 3b. `20 * k^2 * Λ^20 ≤ τ_C * Λ^15`.
  have h20_le_τC : 20 * ((P.k : ℝ) ^ 2) * (P.Λ ^ 20) ≤ P.τ_C * (P.Λ ^ 15) := by
    have hfactor : 20 * ((P.k : ℝ) ^ 2) * (P.Λ ^ 20) =
        (20 * ((P.k : ℝ) ^ 2) * (P.Λ ^ 5)) * (P.Λ ^ 15) := by ring
    rw [hfactor]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    unfold SectionB4Params.τ_C SectionB4Params.Λ
    rw [inv_pow, ← pow_mul, mul_comm P.D₀ 5]
    have hkC_pos_real : (0 : ℝ) < (P.k_C : ℝ) := by exact_mod_cast hkC_pos
    rw [mul_inv_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have hc1 : (20 : ℝ) * ((1000 : ℝ) ^ 12) ≤ (10 : ℝ) ^ 40 := by
      have h1000 : (1000 : ℝ) ^ 12 = (10 : ℝ) ^ 36 := by
        have : (1000 : ℝ) = (10 : ℝ) ^ 3 := by norm_num
        rw [this, ← pow_mul]
      rw [h1000]
      calc
        (20 : ℝ) * ((10 : ℝ) ^ 36) ≤ ((10 : ℝ) ^ 4) * ((10 : ℝ) ^ 36) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (10 : ℝ) ^ 40 := by rw [← pow_add]
    have hc2 : ((P.k : ℝ) ^ 2) * ((P.k_C : ℝ) ^ 12) ≤ (((P.k + 2 : ℕ) : ℝ) ^ 40) := by
      calc
        ((P.k : ℝ) ^ 2) * ((P.k_C : ℝ) ^ 12)
          ≤ (((P.k + 2 : ℕ) : ℝ) ^ 2) * (((P.k + 2 : ℕ) : ℝ) ^ 12) := by gcongr
        _ = (((P.k + 2 : ℕ) : ℝ) ^ 14) := by ring
        _ ≤ (((P.k + 2 : ℕ) : ℝ) ^ 40) := pow_le_pow_right₀ hk2_ge1 (by norm_num)
    calc
      20 * ((P.k : ℝ) ^ 2) * ((1000 * (P.k_C : ℝ)) ^ 12)
        = (20 * ((1000 : ℝ) ^ 12)) * (((P.k : ℝ) ^ 2) * ((P.k_C : ℝ) ^ 12)) := by
          rw [mul_pow]; ring
      _ ≤ ((10 : ℝ) ^ 40) * (((P.k + 2 : ℕ) : ℝ) ^ 40) :=
          mul_le_mul hc1 hc2 (by positivity) (by positivity)
      _ = (10 * ((P.k + 2 : ℕ) : ℝ)) ^ 40 := by rw [← mul_pow]
      _ ≤ (P.P₀ : ℝ) ^ 40 := by gcongr
      _ ≤ (P.P₀ : ℝ) ^ (5 * P.D₀) := pow_le_pow_right₀ hP₀_ge1 (by omega)
  -- 4. Advantage `g / (2 z_i) > Λ^{12} / (32 p)` leaving `> 4 Λ^{15}`.
  have hadv_child : ∀ z_i ∈ Set.Icc (P.γ₀ - P.η) (P.γ₀ + P.η),
      P.Λ ^ 12 / (32 * (P.p : ℝ)) < P.g / (2 * z_i) ∧
      4 * (P.Λ ^ 15) < P.g / (2 * z_i) - P.R * P.η / (P.γ₀ * (P.γ₀ - P.η)) := by
    intro z_i ⟨hz_lo, hz_hi⟩
    have hz_pos : 0 < z_i := lt_of_lt_of_le hγ_sub_η_pos hz_lo
    have hz_lt_2γ : z_i < 2 * P.γ₀ := by
      have : P.η < P.γ₀ := by
        unfold SectionB4Params.η
        calc
          P.Λ ^ 10 * P.γ₀ < (1 / 4 : ℝ) * P.γ₀ := mul_lt_mul_of_pos_right hΛ10_lt_quarter hγ₀_pos
          _ < P.γ₀ := by linarith
      linarith
    have hg_gt : P.Λ ^ 12 * P.γ₀ / (8 * (P.p : ℝ)) < P.g := by
      unfold SectionB4Params.g
      have h1 : P.Λ * (P.Λ * P.η) < P.Λ * P.d := mul_lt_mul_of_pos_left hd_gt_Λη hΛ_pos
      have h2 : P.Λ * (P.Λ * P.η) = P.Λ ^ 12 * P.γ₀ := by
        unfold SectionB4Params.η; ring
      rw [← h2]
      exact div_lt_div_of_pos_right h1 (by positivity)
    have hfirst : P.Λ ^ 12 / (32 * (P.p : ℝ)) < P.g / (2 * z_i) := by
      calc
        P.Λ ^ 12 / (32 * (P.p : ℝ))
          = (P.Λ ^ 12 * P.γ₀ / (8 * (P.p : ℝ))) / (4 * P.γ₀) := by
            have hγ_ne : P.γ₀ ≠ 0 := hγ₀_pos.ne'
            have hp_ne : (P.p : ℝ) ≠ 0 := hp_real_pos.ne'
            field_simp
            ring
        _ < P.g / (2 * z_i) := by
            have h2z_lt : 2 * z_i < 4 * P.γ₀ := by linarith
            calc
              (P.Λ ^ 12 * P.γ₀ / (8 * (P.p : ℝ))) / (4 * P.γ₀)
                < P.g / (4 * P.γ₀) := div_lt_div_of_pos_right hg_gt (by positivity)
              _ < P.g / (2 * z_i) :=
                div_lt_div_of_pos_left (by unfold SectionB4Params.g; positivity) (by positivity) h2z_lt
    have hτ_le1 : P.τ_C ≤ 1 := by
      unfold SectionB4Params.τ_C
      have hkC1 : (1 : ℝ) ≤ 1000 * (P.k_C : ℝ) := by
        have : (1 : ℝ) ≤ (P.k_C : ℝ) := by exact_mod_cast hkC_pos
        linarith
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hkC1)
    have herr_le_Λ15 : P.R * P.η / (P.γ₀ * (P.γ₀ - P.η)) ≤ P.Λ ^ 15 := by
      calc
        P.R * P.η / (P.γ₀ * (P.γ₀ - P.η))
          ≤ 20 * ((P.k : ℝ) ^ 2) * (P.Λ ^ 20) := hunit_err_le_20
        _ ≤ P.τ_C * (P.Λ ^ 15) := h20_le_τC
        _ ≤ 1 * (P.Λ ^ 15) := mul_le_mul_of_nonneg_right hτ_le1 (by positivity)
        _ = P.Λ ^ 15 := one_mul _
    have h5_lt : 5 * (P.Λ ^ 15) < P.Λ ^ 12 / (32 * (P.p : ℝ)) := by
      have hsplit : 5 * (P.Λ ^ 15) = (5 * (P.Λ ^ 3)) * (P.Λ ^ 12) := by ring
      rw [hsplit, div_eq_inv_mul]
      refine mul_lt_mul_of_pos_right ?_ (by positivity)
      unfold SectionB4Params.Λ
      rw [inv_pow, ← pow_mul, mul_comm P.D₀ 3, mul_inv_lt_iff₀ (by positivity),
        inv_mul_eq_div, lt_div_iff₀ (by positivity)]
      calc
        5 * (32 * (P.p : ℝ)) = 160 * (P.p : ℝ) := by ring
        _ ≤ 160 * ((P.k + 2 : ℕ) : ℝ) := by gcongr; omega
        _ < 1000 * (((P.k + 2 : ℕ) : ℝ) ^ 3) := by
            have hpow3 : ((P.k + 2 : ℕ) : ℝ) ≤ (((P.k + 2 : ℕ) : ℝ) ^ 3) :=
              le_self_pow₀ hk2_ge1 (by norm_num)
            have hpos3 : 0 < (((P.k + 2 : ℕ) : ℝ) ^ 3) := by positivity
            linarith
        _ = (10 * ((P.k + 2 : ℕ) : ℝ)) ^ 3 := by ring
        _ ≤ (P.P₀ : ℝ) ^ 3 := by gcongr
        _ ≤ (P.P₀ : ℝ) ^ (3 * P.D₀) := pow_le_pow_right₀ hP₀_ge1 (by omega)
    exact ⟨hfirst, by linarith⟩
  -- Unit-change pointwise comparison bound.
  have hunit_pt : ∀ (s₁ s₂ z_i : ℝ),
      s₁ ∈ Set.Icc (0 : ℝ) P.R → s₂ ∈ Set.Icc (0 : ℝ) P.R →
      z_i ∈ Set.Icc (P.γ₀ - P.η) (P.γ₀ + P.η) →
      |(s₁ - s₂) * (1 / P.γ₀ - 1 / z_i)| ≤ P.R * P.η / (P.γ₀ * (P.γ₀ - P.η)) := by
    intro s₁ s₂ z_i ⟨hs₁0, hs₁R⟩ ⟨hs₂0, hs₂R⟩ ⟨hz_lo, hz_hi⟩
    have hz_pos : 0 < z_i := lt_of_lt_of_le hγ_sub_η_pos hz_lo
    have hs_abs : |s₁ - s₂| ≤ P.R := abs_le.mpr ⟨by linarith, by linarith⟩
    have hz_abs : |z_i - P.γ₀| ≤ P.η := abs_le.mpr ⟨by linarith, by linarith⟩
    have hinv_diff : |1 / P.γ₀ - 1 / z_i| ≤ P.η / (P.γ₀ * (P.γ₀ - P.η)) := by
      have hid : 1 / P.γ₀ - 1 / z_i = (z_i - P.γ₀) / (P.γ₀ * z_i) := by
        have hγ_ne : P.γ₀ ≠ 0 := hγ₀_pos.ne'
        have hz_ne : z_i ≠ 0 := hz_pos.ne'
        field_simp
      rw [hid, abs_div, abs_of_pos (mul_pos hγ₀_pos hz_pos)]
      calc
        |z_i - P.γ₀| / (P.γ₀ * z_i)
          ≤ P.η / (P.γ₀ * z_i) := div_le_div_of_nonneg_right hz_abs (by positivity)
        _ ≤ P.η / (P.γ₀ * (P.γ₀ - P.η)) :=
          div_le_div_of_nonneg_left hη_pos.le (by positivity)
            (mul_le_mul_of_nonneg_left hz_lo hγ₀_pos.le)
    rw [abs_mul]
    calc
      |s₁ - s₂| * |1 / P.γ₀ - 1 / z_i|
        ≤ P.R * (P.η / (P.γ₀ * (P.γ₀ - P.η))) :=
          mul_le_mul hs_abs hinv_diff (abs_nonneg _) (by unfold SectionB4Params.R; positivity)
      _ = P.R * P.η / (P.γ₀ * (P.γ₀ - P.η)) := by ring
  -- 5. Pre-grant entrance tolerance `R / (γ₀ - η) ≤ (1000 * k_C)^{-T₀}`.
  have hpregrant_tol : P.R / (P.γ₀ - P.η) ≤ (((1000 * (P.k_C : ℝ)) ^ P.T₀))⁻¹ := by
    calc
      P.R / (P.γ₀ - P.η) ≤ 20 * ((P.k : ℝ) ^ 2) * (P.Λ ^ 10) := hR_div_γ_sub
      _ ≤ (((1000 * (P.k_C : ℝ)) ^ P.T₀))⁻¹ := by
        unfold SectionB4Params.Λ
        rw [inv_pow, ← pow_mul, mul_comm P.D₀ 10]
        have hkC_pos_real : (0 : ℝ) < (P.k_C : ℝ) := by exact_mod_cast hkC_pos
        rw [mul_inv_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
        have hc1 : (20 : ℝ) * ((1000 : ℝ) ^ P.T₀) ≤ (10 : ℝ) ^ (10 * P.D₀) := by
          have h1000 : (1000 : ℝ) ^ P.T₀ = (10 : ℝ) ^ (3 * P.T₀) := by
            have : (1000 : ℝ) = (10 : ℝ) ^ 3 := by norm_num
            rw [this, ← pow_mul]
          rw [h1000]
          calc
            (20 : ℝ) * ((10 : ℝ) ^ (3 * P.T₀))
              ≤ ((10 : ℝ) ^ 2) * ((10 : ℝ) ^ (3 * P.T₀)) :=
                mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = (10 : ℝ) ^ (2 + 3 * P.T₀) := by rw [← pow_add]
            _ ≤ (10 : ℝ) ^ (10 * P.D₀) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hc2 : ((P.k : ℝ) ^ 2) * ((P.k_C : ℝ) ^ P.T₀) ≤ (((P.k + 2 : ℕ) : ℝ) ^ (10 * P.D₀)) := by
          calc
            ((P.k : ℝ) ^ 2) * ((P.k_C : ℝ) ^ P.T₀)
              ≤ (((P.k + 2 : ℕ) : ℝ) ^ 2) * (((P.k + 2 : ℕ) : ℝ) ^ P.T₀) := by gcongr
            _ = (((P.k + 2 : ℕ) : ℝ) ^ (2 + P.T₀)) := by rw [← pow_add]
            _ ≤ (((P.k + 2 : ℕ) : ℝ) ^ (10 * P.D₀)) := pow_le_pow_right₀ hk2_ge1 (by omega)
        calc
          20 * ((P.k : ℝ) ^ 2) * ((1000 * (P.k_C : ℝ)) ^ P.T₀)
            = (20 * ((1000 : ℝ) ^ P.T₀)) * (((P.k : ℝ) ^ 2) * ((P.k_C : ℝ) ^ P.T₀)) := by
              rw [mul_pow]; ring
          _ ≤ ((10 : ℝ) ^ (10 * P.D₀)) * (((P.k + 2 : ℕ) : ℝ) ^ (10 * P.D₀)) :=
              mul_le_mul hc1 hc2 (by positivity) (by positivity)
          _ = (10 * ((P.k + 2 : ℕ) : ℝ)) ^ (10 * P.D₀) := by rw [← mul_pow]
          _ ≤ (P.P₀ : ℝ) ^ (10 * P.D₀) := by gcongr
  -- 6. Prescribed child parameter `Λ_C ^ 30 ≤ Λ ^ 15`.
  have hΛC_le_Λ : P.Λ_C ^ 30 ≤ P.Λ ^ 15 := by
    have hP₀_le_PC2 : P.P₀ ≤ P.P_C ^ 2 := by
      unfold SectionB4Params.P₀ SectionB4Params.P_C
      have hL_sq : P.L₀ ≤ P.L₀ ^ 2 := Nat.le_self_pow (by norm_num) P.L₀
      have hk_sq : P.k + 2 ≤ (P.k_C + 2) ^ 2 := by
        have h1 : P.k + 2 ≤ 2 * P.k_C + 4 := by omega
        have h2 : 2 * P.k_C + 4 ≤ (P.k_C + 2) * (P.k_C + 2) := by
          have : 2 * (P.k_C + 2) ≤ (P.k_C + 2) * (P.k_C + 2) :=
            Nat.mul_le_mul_right (P.k_C + 2) (by omega)
          omega
        simpa [sq] using h1.trans h2
      calc
        P.L₀ * (P.k + 2) ≤ (P.L₀ ^ 2) * ((P.k_C + 2) ^ 2) := Nat.mul_le_mul hL_sq hk_sq
        _ = (P.L₀ * (P.k_C + 2)) ^ 2 := by ring
    have hPC_pos : (0 : ℝ) < (P.P_C : ℝ) := by
      unfold SectionB4Params.P_C; positivity
    have hreal_le : (P.P₀ : ℝ) ≤ (P.P_C : ℝ) ^ 2 := by exact_mod_cast hP₀_le_PC2
    have hpow_le : (P.P₀ : ℝ) ^ (15 * P.D₀) ≤ (P.P_C : ℝ) ^ (30 * P.D₀) := by
      calc
        (P.P₀ : ℝ) ^ (15 * P.D₀)
          ≤ ((P.P_C : ℝ) ^ 2) ^ (15 * P.D₀) := by gcongr
        _ = (P.P_C : ℝ) ^ (30 * P.D₀) := by
            rw [← pow_mul]
            exact congrArg ((P.P_C : ℝ) ^ ·) (by omega)
    unfold SectionB4Params.Λ_C SectionB4Params.Λ
    rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm P.D₀ 30, mul_comm P.D₀ 15]
    exact inv_anti₀ (by positivity) hpow_le
  exact ⟨hpg_le_η, hpg_lt_des, hout_gt_18, hkR_lt_quarter, hγ_sub_η_pos,
    hunit_err_le_20, h20_le_τC, hd_gt_Λη, hadv_child, hunit_pt, hpregrant_tol, hΛC_le_Λ⟩

end MedianOptionFamilies

/-! ## Section B.5 (`sec:B.5`, pp. 35–36): Division Cost Accounting Bounds -/

section DivisionCostAccounting

/-- **Ordinary division without restart** (Section B.5, lines 1857–1859):
1. When `p ≤ s`, `p` never exceeds the initial budget `8 * (s + 1)`, so no restart is possible.
2. Before any restart (when planned parts are kept), the number of ordinary representatives `R` is
   at most `min p (16 * (s + 1)) ≤ 16 * (1 + min p s)`, so rounding cost `k^2 * R` is bounded by
   `16 * k^2 * (1 + min p s)`. -/
theorem ordinary_division_no_restart_cost_le
    (k p s R : ℕ)
    (hR_p : R ≤ p) (hR_bud : R ≤ 16 * (s + 1)) :
    (p ≤ s → p ≤ 8 * (s + 1)) ∧
    k ^ 2 * R ≤ 16 * k ^ 2 * (1 + min p s) := by
  refine ⟨fun hps => by omega, ?_⟩
  have hR_le : R ≤ 16 * (1 + min p s) := by
    rcases le_total p s with hps | hsp
    · rw [min_eq_left hps]; omega
    · rw [min_eq_right hsp]; omega
  calc
    k ^ 2 * R ≤ k ^ 2 * (16 * (1 + min p s)) := Nat.mul_le_mul_left (k ^ 2) hR_le
    _ = 16 * k ^ 2 * (1 + min p s) := by ring

/-- **Restarted division charge split** (Section B.5, lines 1859–1862):
At a division that restarts (`8 * (s + 1) < r ≤ p`) and succeeds with `t ≥ r - s` designated
buyers:
1. Pre-restart work `16 * k^2 * (s + 1)` equals `16 * k^2 * (1 + min p s)` (paid locally).
2. `r < 2 * t` (`7 * r < 8 * t`), so post-restart doubled-budget work `≤ C_work * k^2 * r` is
   bounded by `2 * C_work * k^2 * t` (charged as inherited work to the largest child `|C| > k / 2`). -/
theorem restarted_division_split_charge_le
    {k p s r t C_work : ℕ}
    (hr_gt : 8 * (s + 1) < r) (hr_le_p : r ≤ p) (ht_ge : r - s ≤ t) :
    16 * k ^ 2 * (s + 1) = 16 * k ^ 2 * (1 + min p s) ∧
    r < 2 * t ∧
    C_work * k ^ 2 * r ≤ 2 * C_work * k ^ 2 * t := by
  have hsp : s ≤ p := by omega
  refine ⟨by rw [min_eq_right hsp]; ring, by omega, ?_⟩
  have hr_2t : r ≤ 2 * t := by omega
  calc
    C_work * k ^ 2 * r ≤ C_work * k ^ 2 * (2 * t) := Nat.mul_le_mul_left _ hr_2t
    _ = 2 * C_work * k ^ 2 * t := by ring

/-- **Large-rank stop division cost bound** (Section B.5, lines 1864–1867 & Section B.3, line 1681):
1. The Section B.3 reserve/allocation exponent `45 / 16 = 2.8125` is strictly smaller than the
   large-rank preparation exponent `59 / 20 = 2.95`.
2. When pre-stop preparation costs `≤ C_prep * k^2 * R_pre` with `R_pre ≤ k^{0.95}`, while both `p`
   and the actual smaller replacement side `s` are at least `k^{0.95} / 8` (from `r ≥ k^{0.95} / 2`
   and `s ≥ ⌊r / 4⌋`), and Section B.3 triples cost `≤ C_tr * k * e_+` (from `≤ 2 * e_+` triples at
   `O(k)` per triple), total cost is bounded by
   `8 * C_prep * k^2 * (1 + min(p, s)) + C_tr * k * e_+`. -/
theorem large_rank_stop_division_cost_le
    {k p s e_plus : ℕ} {K095 R_pre C_prep C_tr : ℝ}
    (hC_prep : 0 ≤ C_prep)
    (hR_pre : R_pre ≤ K095)
    (hp_ge : K095 / 8 ≤ (p : ℝ))
    (hs_ge : K095 / 8 ≤ (s : ℝ)) :
    ((45 : ℝ) / 16 < (59 : ℝ) / 20) ∧
    C_prep * ((k : ℝ) ^ 2) * R_pre + C_tr * (k : ℝ) * (e_plus : ℝ) ≤
      8 * C_prep * ((k : ℝ) ^ 2) * (1 + min (p : ℝ) (s : ℝ)) +
        C_tr * (k : ℝ) * (e_plus : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  have hmin_ge : K095 ≤ 8 * (1 + min (p : ℝ) (s : ℝ)) := by
    have : K095 / 8 ≤ min (p : ℝ) (s : ℝ) := le_min hp_ge hs_ge
    linarith
  have hR_le : R_pre ≤ 8 * (1 + min (p : ℝ) (s : ℝ)) := hR_pre.trans hmin_ge
  have hmul : C_prep * ((k : ℝ) ^ 2) * R_pre ≤
      C_prep * ((k : ℝ) ^ 2) * (8 * (1 + min (p : ℝ) (s : ℝ))) :=
    mul_le_mul_of_nonneg_left hR_le (by positivity)
  linarith

/-- **Paying the inherited charge `C_inh * v^2 * t` at a receiving child of size `k > v / 2`**
(Section B.5, lines 1869–1874):
The receiving child has `v < 2 * k` (`v ≤ 2 * k`) and immediately divides its positive bank so
`p = k` (with `s ≤ k`, hence `min p s = s`).
1. **Prescribed parts kept**: each part contains `> t / 3` buyers (`(t : ℝ) / 3 ≤ (s : ℝ)`), so
   `C_inh * v^2 * t ≤ 12 * C_inh * k^2 * (1 + min(p, s))`.
2. **Large-rank stop replaces child plan**: `t ≤ 2 * K095` (since `t < v^{0.95} < (2 k)^{0.95} ≤ 2 k^{0.95}`)
   and the replacement smaller side has `s ≥ K095 / 8`, so `t ≤ 16 * s` and
   `C_inh * v^2 * t ≤ 64 * C_inh * k^2 * (1 + min(p, s))`. -/
theorem inherited_parent_charge_le
    {v k p s t : ℕ} {C_inh K095 : ℝ}
    (hC_inh : 0 ≤ C_inh)
    (hv_lt : v < 2 * k)
    (hp_eq : p = k)
    (hs_le : s ≤ k) :
    ((t : ℝ) / 3 ≤ (s : ℝ) →
      C_inh * ((v : ℝ) ^ 2) * (t : ℝ) ≤
        12 * C_inh * ((k : ℝ) ^ 2) * (1 + min (p : ℝ) (s : ℝ))) ∧
    ((t : ℝ) ≤ 2 * K095 → K095 / 8 ≤ (s : ℝ) →
      C_inh * ((v : ℝ) ^ 2) * (t : ℝ) ≤
        64 * C_inh * ((k : ℝ) ^ 2) * (1 + min (p : ℝ) (s : ℝ))) := by
  have hv_le : (v : ℝ) ≤ 2 * (k : ℝ) := by
    have : v ≤ 2 * k := le_of_lt hv_lt
    exact_mod_cast this
  have hv2_le : (v : ℝ) ^ 2 ≤ 4 * ((k : ℝ) ^ 2) := by
    have hv_nn : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
    nlinarith
  have hmin_eq : min (p : ℝ) (s : ℝ) = (s : ℝ) := by
    rw [hp_eq]
    exact min_eq_right (by exact_mod_cast hs_le)
  rw [hmin_eq]
  constructor
  · intro ht_3s
    have ht_le : (t : ℝ) ≤ 3 * (1 + (s : ℝ)) := by linarith
    have hvt : ((v : ℝ) ^ 2) * (t : ℝ) ≤ (4 * ((k : ℝ) ^ 2)) * (3 * (1 + (s : ℝ))) :=
      mul_le_mul hv2_le ht_le (Nat.cast_nonneg t) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hvt hC_inh
    linarith
  · intro ht_2K hs_K
    have ht_le : (t : ℝ) ≤ 16 * (1 + (s : ℝ)) := by linarith
    have hvt : ((v : ℝ) ^ 2) * (t : ℝ) ≤ (4 * ((k : ℝ) ^ 2)) * (16 * (1 + (s : ℝ))) :=
      mul_le_mul hv2_le ht_le (Nat.cast_nonneg t) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hvt hC_inh
    linarith

/-- **Unified amortized division query-cost bound** (Section B.5, lines 1842–1845):
Combining local division cost (`≤ C_loc * (k^2 * (1 + min(p, s)) + k * e_+)`, where `e_+ = 0` on
an ordinary rounded return and `e_+ = E_cl` on a Section B.3 large-rank return) with an optional
inherited parent charge (`≤ C_par * k^2 * (1 + min(p, s))`), total amortized division cost is
`O(k^2 * (1 + min(p, s)) + k * e_+)`. -/
theorem division_total_amortized_cost_le
    {k p s e_plus : ℕ} {localCost inheritedCost C_loc C_par : ℝ}
    (hloc : localCost ≤ C_loc * (((k : ℝ) ^ 2) * (1 + min (p : ℝ) (s : ℝ)) + (k : ℝ) * (e_plus : ℝ)))
    (hinh : inheritedCost ≤ C_par * ((k : ℝ) ^ 2) * (1 + min (p : ℝ) (s : ℝ)))
    (hC_par : 0 ≤ C_par) :
    localCost + inheritedCost ≤
      (C_loc + C_par) * (((k : ℝ) ^ 2) * (1 + min (p : ℝ) (s : ℝ)) + (k : ℝ) * (e_plus : ℝ)) := by
  have hke_nn : 0 ≤ C_par * ((k : ℝ) * (e_plus : ℝ)) := by positivity
  linarith

end DivisionCostAccounting

end LeanCubic.UpperBound
