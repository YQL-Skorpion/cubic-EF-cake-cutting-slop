import Mathlib

/-!
# Section 4.4: Financing a single exchange

This file formalizes the real-arithmetic content of Section 4.4 of `near_cubic.tex`
(lines 639–711, PDF pp. 11–12). Throughout, `N = N_slots k = 1000 k`, `τ_k = tau k = N^{-12}` and
`K = K_scale k = N^{600}`.

* **Part 1** (lines 640–661). `FinHyp` collects the hypotheses on `t`, `e`, `σ`, `b`, `D` and the
  pre-switch shortfalls. `FinHyp.mono` shows that they persist when the backup tests increase the
  `D_i`, and `FinHyp.switch_le` bounds the shortfall after one backup switch by
  `(16 N + 4) D_i + σ b_i`. `anchor_of_marks` builds the anchor from the latest mark, and
  `AnchorSpec` records what we use about it. `D_le_bank` proves `D_i ≤ v_i(B ∪ A)/K` in every row,
  `comparison_shift_le` bounds the effect of removing a layer and of two swaps by `10 e b_i`, and
  `baseline_null` and `baseline_shortfall_lt` give the baseline shortfall in any enlarged bank.
* **Part 2** (lines 666–673). `one_crop` treats the one-crop test.
* **Part 3** (lines 674–689). `two_crops` treats the two-crops test.
* **Part 4** (lines 690–711). `all_crops` treats the withdrawal of all the crops, and
  `exchange_params` collects the parameters of the exchange by Proposition 1. `trial_shortfall`
  and `credits_total_le` bound the shortfall of a trial and the total credits.

A buyer's row `T` lists her values of the labels in the units of the current bank, and
`ShortfallLE T p m E` says that, under the credits `p`, no label beats her matched label `m` by
more than `E`. A withdrawn crop lowers the label it came from, and a credit raises it.

## Powers of `N`

All the statements write `N^{-a}` as `NinvPow k a`, which is defined as
`((N_slots k : ℝ))⁻¹ ^ a` (see `NinvPow_def`), and `K_scale k` is defined as `(N_slots k : ℝ) ^ 600`
(see `K_scale_def`). Both are irreducible on purpose. In this Mathlib, `<` on `ℝ` is a
pattern-matching definition, so Lean reduces both sides of a strict inequality whenever it
reduces its type, e.g. to look for further binders after a `∀`. Applying a lemma, or even passing
a hypothesis, whose type contains a strict inequality with a literal power such as
`x < ((N_slots k : ℝ))⁻¹ ^ 500` therefore unfolds the power factor by factor and exceeds the
maximum recursion depth. With `NinvPow` and `K_scale` irreducible, this never happens.
-/

namespace LeanAlmostCubic.Section4.Finance

open Finset

/-! ## Parameters -/

/-- The number of slots `N = 1000 k`. -/
def N_slots (k : ℕ) : ℕ := 1000 * k

/-- The entry shortfall `τ_k = (1000 k)^{-12}`. -/
noncomputable def tau (k : ℕ) : ℝ := ((1000 * (k : ℝ)))⁻¹ ^ 12

/-- The witness scale `K = N^{600}`. It is irreducible, so that `N^{600}` is never unfolded. -/
noncomputable irreducible_def K_scale (k : ℕ) : ℝ := ((N_slots k : ℝ)) ^ 600

/-- `NinvPow k a = N^{-a}`. It is irreducible, so that literal exponents are never unfolded. -/
noncomputable irreducible_def NinvPow (k a : ℕ) : ℝ := ((N_slots k : ℝ))⁻¹ ^ a

/-! ## Powers of `N⁻¹` -/

section Powers

variable {k : ℕ}

lemma N_slots_cast (k : ℕ) : (N_slots k : ℝ) = 1000 * (k : ℝ) := by
  unfold N_slots; push_cast; ring

lemma N_slots_ge (hk : 2 ≤ k) : (2000 : ℝ) ≤ (N_slots k : ℝ) := by
  rw [N_slots_cast]
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

lemma N_slots_pos (hk : 2 ≤ k) : (0 : ℝ) < (N_slots k : ℝ) := by
  linarith [N_slots_ge hk]

lemma Ninv_pos (hk : 2 ≤ k) : (0 : ℝ) < ((N_slots k : ℝ))⁻¹ :=
  inv_pos.mpr (N_slots_pos hk)

lemma Ninv_le (hk : 2 ≤ k) : ((N_slots k : ℝ))⁻¹ ≤ 1 / 2000 := by
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (N_slots_ge hk)

lemma NinvPow_pos (hk : 2 ≤ k) (a : ℕ) : 0 < NinvPow k a := by
  rw [NinvPow_def]; exact pow_pos (Ninv_pos hk) a

lemma NinvPow_zero (k : ℕ) : NinvPow k 0 = 1 := by
  rw [NinvPow_def, pow_zero]

lemma NinvPow_one (k : ℕ) : NinvPow k 1 = ((N_slots k : ℝ))⁻¹ := by
  rw [NinvPow_def, pow_one]

lemma NinvPow_mul (k : ℕ) {a b c : ℕ} (h : a + b = c) :
    NinvPow k a * NinvPow k b = NinvPow k c := by
  rw [NinvPow_def, NinvPow_def, NinvPow_def, ← pow_add, h]

lemma NinvPow_anti (hk : 2 ≤ k) {a b : ℕ} (h : b ≤ a) : NinvPow k a ≤ NinvPow k b := by
  rw [NinvPow_def, NinvPow_def]
  exact pow_le_pow_of_le_one (Ninv_pos hk).le (by linarith [Ninv_le hk]) h

lemma NinvPow_le_one (hk : 2 ≤ k) (a : ℕ) : NinvPow k a ≤ 1 := by
  simpa [NinvPow_zero] using NinvPow_anti hk (Nat.zero_le a)

/-- One more factor of `N⁻¹` gains at least a factor `2000`. -/
lemma NinvPow_succ_le (hk : 2 ≤ k) {a b : ℕ} (h : b + 1 ≤ a) :
    NinvPow k a ≤ NinvPow k b / 2000 := by
  have h1 : NinvPow k a ≤ NinvPow k b * NinvPow k 1 :=
    (NinvPow_anti hk h).trans_eq (NinvPow_mul k rfl).symm
  have h2 : NinvPow k 1 ≤ 1 / 2000 := (NinvPow_one k).trans_le (Ninv_le hk)
  have h3 := NinvPow_pos hk b
  nlinarith

lemma N_mul_NinvPow (hk : 2 ≤ k) {a b : ℕ} (h : a = b + 1) :
    (N_slots k : ℝ) * NinvPow k a = NinvPow k b := by
  subst h
  have h1 : (N_slots k : ℝ) * NinvPow k 1 = 1 := by
    rw [NinvPow_one]; exact mul_inv_cancel₀ (N_slots_pos hk).ne'
  rw [← NinvPow_mul k (a := b) (b := 1) rfl]
  calc (N_slots k : ℝ) * (NinvPow k b * NinvPow k 1)
        = NinvPow k b * ((N_slots k : ℝ) * NinvPow k 1) := by ring
    _ = NinvPow k b := by rw [h1, mul_one]

lemma k_mul_NinvPow (hk : 2 ≤ k) {a b : ℕ} (h : a = b + 1) :
    (k : ℝ) * NinvPow k a = NinvPow k b / 1000 := by
  have h1 := N_mul_NinvPow hk h
  rw [N_slots_cast] at h1
  linarith

lemma ksq_mul_NinvPow (hk : 2 ≤ k) {a b : ℕ} (h : a = b + 2) :
    (k : ℝ) ^ 2 * NinvPow k a = NinvPow k b / 1000000 := by
  have h1 := k_mul_NinvPow hk (a := a) (b := b + 1) (by omega)
  have h2 := k_mul_NinvPow hk (a := b + 1) (b := b) rfl
  calc (k : ℝ) ^ 2 * NinvPow k a = (k : ℝ) * ((k : ℝ) * NinvPow k a) := by ring
    _ = NinvPow k b / 1000000 := by rw [h1, mul_div_assoc', h2]; ring

lemma tau_eq (k : ℕ) : tau k = NinvPow k 12 := by
  unfold tau; rw [NinvPow_def, N_slots_cast]

lemma K_inv (k : ℕ) : (K_scale k)⁻¹ = NinvPow k 600 := by
  rw [K_scale_def, NinvPow_def, inv_pow]

lemma one_div_K (k : ℕ) : 1 / K_scale k = NinvPow k 600 := by
  rw [one_div, K_inv]

lemma K_pos (hk : 2 ≤ k) : 0 < K_scale k := by
  have h : 0 < (K_scale k)⁻¹ := by rw [K_inv]; exact NinvPow_pos hk 600
  exact inv_pos.mp h

lemma K_mul_NinvPow (hk : 2 ≤ k) : K_scale k * NinvPow k 600 = 1 := by
  have h := mul_inv_cancel₀ (K_pos hk).ne'
  rwa [K_inv] at h

/-- `K N^{-a} = N^{-(a-600)}`. -/
lemma K_mul_NinvPow' (hk : 2 ≤ k) {a b : ℕ} (h : a = b + 600) :
    K_scale k * NinvPow k a = NinvPow k b := by
  rw [← NinvPow_mul k (a := b) (b := 600) h.symm]
  calc K_scale k * (NinvPow k b * NinvPow k 600)
        = NinvPow k b * (K_scale k * NinvPow k 600) := by ring
    _ = NinvPow k b := by rw [K_mul_NinvPow hk, mul_one]

lemma k_pos (hk : 2 ≤ k) : (0 : ℝ) < k := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

lemma k_ge_two (hk : 2 ≤ k) : (2 : ℝ) ≤ k := by exact_mod_cast hk

end Powers

/-! ## 1. Hypotheses, the anchor and the baseline shortfall (lines 640–661) -/

section Baseline

variable {k : ℕ}

/-- The hypotheses of Section 4.4 (lines 640–646): some row has `D_i > t b_i`, and the tested
matching has shortfall at most `16 N D_i + σ b_i` in every row before the backup switch. A row
with `D_i = b_i = 0` has zero shortfall. -/
structure FinHyp (k : ℕ) (t e sigma : ℝ) (b D shortfall₀ : Fin k → ℝ) : Prop where
  two_le : 2 ≤ k
  t_pos : 0 < t
  t_le : t ≤ NinvPow k 1200
  e_nonneg : 0 ≤ e
  e_le : e ≤ t * NinvPow k 16
  sigma_nonneg : 0 ≤ sigma
  sigma_le : sigma ≤ NinvPow k 510
  b_nonneg : ∀ i, 0 ≤ b i
  D_nonneg : ∀ i, 0 ≤ D i
  marked : ∃ i, t * b i < D i
  shortfall_le : ∀ i, shortfall₀ i ≤ 16 * (N_slots k : ℝ) * D i + sigma * b i
  shortfall_null : ∀ i, D i = 0 → b i = 0 → shortfall₀ i = 0

namespace FinHyp

variable {t e sigma : ℝ} {b D s₀ : Fin k → ℝ}

/-- `t ≤ N^{-1200} ≤ N^{-600} = 1/K`. -/
lemma t_le_invK (h : FinHyp k t e sigma b D s₀) : t ≤ NinvPow k 600 :=
  h.t_le.trans (NinvPow_anti h.two_le (by norm_num))

/-- `t ≤ N^{-1200} < N^{-600} = 1/K`. -/
lemma t_le_inv_K (h : FinHyp k t e sigma b D s₀) : t ≤ 1 / K_scale k := by
  rw [one_div_K]; exact h.t_le_invK

lemma t_le_one (h : FinHyp k t e sigma b D s₀) : t ≤ 1 :=
  h.t_le.trans (NinvPow_le_one h.two_le 1200)

/-- `e ≤ t N^{-16} ≤ t`. -/
lemma e_le_t (h : FinHyp k t e sigma b D s₀) : e ≤ t := by
  have h1 := h.e_le
  have h2 := NinvPow_le_one h.two_le 16
  have h3 := h.t_pos
  nlinarith

/-- The hypotheses persist when the backup tests increase the `D_i` (line 646). -/
theorem mono (h : FinHyp k t e sigma b D s₀) {D' : Fin k → ℝ} (hD : ∀ i, D i ≤ D' i) :
    FinHyp k t e sigma b D' s₀ := by
  refine ⟨h.two_le, h.t_pos, h.t_le, h.e_nonneg, h.e_le, h.sigma_nonneg, h.sigma_le, h.b_nonneg,
    fun i => (h.D_nonneg i).trans (hD i), ?_, fun i => ?_, fun i hD0 hb0 => ?_⟩
  · obtain ⟨i, hi⟩ := h.marked
    exact ⟨i, hi.trans_le (hD i)⟩
  · have h1 := h.shortfall_le i
    have h2 := N_slots_pos h.two_le
    have h3 := mul_le_mul_of_nonneg_left (hD i) h2.le
    nlinarith
  · exact h.shortfall_null i (le_antisymm (hD0 ▸ hD i) (h.D_nonneg i)) hb0

/-- After at most one backup switch, which changes a shortfall by at most `4 D_i`
(lines 632–634), every shortfall is at most `(16 N + 4) D_i + σ b_i`. -/
theorem switch_le (h : FinHyp k t e sigma b D s₀) {s₁ : Fin k → ℝ}
    (hs : ∀ i, s₁ i ≤ s₀ i + 4 * D i) (i : Fin k) :
    s₁ i ≤ (16 * (N_slots k : ℝ) + 4) * D i + sigma * b i := by
  have h1 := h.shortfall_le i
  have h2 := hs i
  linarith

end FinHyp

/-- The anchor `A` (lines 648–650). It ends at the latest mark of `K D_i` among the rows with
`D_i > t b_i`, and `i₀` is its last marker. So `i₀` values `A` at exactly `K D_{i₀}`, and every
other marking row values `A` at least at `K D_i`. -/
structure AnchorSpec (k : ℕ) (t : ℝ) (b D vA : Fin k → ℝ) (i₀ : Fin k) : Prop where
  marks : t * b i₀ < D i₀
  val_last : vA i₀ = K_scale k * D i₀
  val_marking : ∀ i, t * b i < D i → K_scale k * D i ≤ vA i
  nonneg : ∀ i, 0 ≤ vA i

section Anchor

variable {t e sigma : ℝ} {b D s₀ vA : Fin k → ℝ} {i₀ : Fin k}

/-- Taking the latest mark gives an anchor (lines 648–650). Here `F i x` is row `i`'s value of
the prefix of the parent ending at `x`, and row `i` marks `K D_i` at `pos i`. -/
theorem anchor_of_marks (h : FinHyp k t e sigma b D s₀) (F : Fin k → ℝ → ℝ)
    (hmono : ∀ i, Monotone (F i)) (hF0 : ∀ i x, 0 ≤ F i x) (pos : Fin k → ℝ)
    (hpos : ∀ i, t * b i < D i → F i (pos i) = K_scale k * D i) :
    ∃ i₀, (∀ i, t * b i < D i → pos i ≤ pos i₀) ∧
      AnchorSpec k t b D (fun i => F i (pos i₀)) i₀ := by
  classical
  obtain ⟨i₁, hi₁⟩ := h.marked
  have hne : (univ.filter fun i => t * b i < D i).Nonempty := ⟨i₁, by simpa using hi₁⟩
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image _ pos hne
  have hi₀' : t * b i₀ < D i₀ := by simpa using hi₀
  have hmax' : ∀ i, t * b i < D i → pos i ≤ pos i₀ := fun i hi => hmax i (by simpa using hi)
  refine ⟨i₀, hmax', ⟨hi₀', hpos i₀ hi₀', fun i hi => ?_, fun i => hF0 i _⟩⟩
  rw [← hpos i hi]
  exact hmono i (hmax' i hi)

/-- The last marker values the anchor positively. -/
lemma AnchorSpec.last_pos (hA : AnchorSpec k t b D vA i₀) (hk : 2 ≤ k) (ht : 0 < t)
    (hb : ∀ i, 0 ≤ b i) : 0 < vA i₀ := by
  have h1 : 0 < D i₀ := lt_of_le_of_lt (mul_nonneg ht.le (hb i₀)) hA.marks
  rw [hA.val_last]
  exact mul_pos (K_pos hk) h1

/-- For every row, `D_i ≤ v_i(B ∪ A) / K` (lines 653–654): by the anchor on the marking rows, and
by `t ≤ 1/K` on the others. -/
theorem D_le_bank (h : FinHyp k t e sigma b D s₀) (hA : AnchorSpec k t b D vA i₀) (i : Fin k) :
    D i ≤ (b i + vA i) / K_scale k := by
  have hK := K_pos h.two_le
  rw [le_div_iff₀ hK]
  by_cases hm : t * b i < D i
  · have := hA.val_marking i hm
    have := h.b_nonneg i
    linarith
  · have h1 : D i ≤ t * b i := not_lt.mp hm
    have h2 : t * K_scale k ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h.t_le_invK hK.le
      rw [K_mul_NinvPow h.two_le] at this
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (h.b_nonneg i)
    have h4 := hA.nonneg i
    have h5 := mul_le_mul_of_nonneg_right h1 hK.le
    nlinarith

end Anchor

/-- Swapping two parents between the labels `ℓ₁` and `ℓ₂` changes column `ℓ₁` by `δ` and
column `ℓ₂` by `-δ`. -/
noncomputable def swapShift (ℓ₁ ℓ₂ : Fin k) (δ : ℝ) (ℓ : Fin k) : ℝ :=
  if ℓ = ℓ₁ then δ else if ℓ = ℓ₂ then -δ else 0

lemma abs_swapShift_le (ℓ₁ ℓ₂ : Fin k) (δ : ℝ) (ℓ : Fin k) :
    |swapShift ℓ₁ ℓ₂ δ ℓ| ≤ |δ| := by
  unfold swapShift
  split_ifs <;> simp

/-- Removing a whole near-stock layer, of value diameter at most `e b_i` in row `i`, and
repositioning up to two parents by swaps, each moving a near-stock parent of value within
`e b_i`, changes each comparison of row `i` by at most `5 e b_i ≤ 10 e b_i` (lines 655–658). -/
theorem comparison_shift_le {e bi : ℝ} {col col' layer : Fin k → ℝ}
    (hlayer : ∀ ℓ ℓ', |layer ℓ - layer ℓ'| ≤ e * bi)
    (sw₁ sw₂ : Fin k × Fin k) {δ₁ δ₂ : ℝ} (hδ₁ : |δ₁| ≤ e * bi) (hδ₂ : |δ₂| ≤ e * bi)
    (hcol : ∀ ℓ, col' ℓ = col ℓ - layer ℓ + swapShift sw₁.1 sw₁.2 δ₁ ℓ +
      swapShift sw₂.1 sw₂.2 δ₂ ℓ)
    (ℓ ℓ' : Fin k) : |(col' ℓ - col' ℓ') - (col ℓ - col ℓ')| ≤ 10 * e * bi := by
  have h0 : 0 ≤ e * bi := (abs_nonneg δ₁).trans hδ₁
  have a1 := abs_le.mp (hlayer ℓ ℓ')
  have a2 := abs_le.mp ((abs_swapShift_le sw₁.1 sw₁.2 δ₁ ℓ).trans hδ₁)
  have a3 := abs_le.mp ((abs_swapShift_le sw₁.1 sw₁.2 δ₁ ℓ').trans hδ₁)
  have a4 := abs_le.mp ((abs_swapShift_le sw₂.1 sw₂.2 δ₂ ℓ).trans hδ₂)
  have a5 := abs_le.mp ((abs_swapShift_le sw₂.1 sw₂.2 δ₂ ℓ').trans hδ₂)
  rw [hcol ℓ, hcol ℓ', abs_le]
  constructor <;> linarith

section Bank

variable {t e sigma : ℝ} {b D s₀ vA vBank : Fin k → ℝ} {i₀ : Fin k}

/-- A null row of an enlarged bank `B ∪ A ∪ …` has `D_i = b_i = 0` and zero shortfall, so its
holder keeps an actual open favorite (line 661). -/
theorem baseline_null (h : FinHyp k t e sigma b D s₀) (hA : AnchorSpec k t b D vA i₀)
    (hB : ∀ i, b i + vA i ≤ vBank i) {i : Fin k} (h0 : vBank i = 0) :
    b i = 0 ∧ vA i = 0 ∧ D i = 0 ∧ s₀ i = 0 ∧ e * b i = 0 := by
  have hb := h.b_nonneg i
  have ha := hA.nonneg i
  have hBi := hB i
  have hb0 : b i = 0 := by linarith
  have ha0 : vA i = 0 := by linarith
  have hD0 : D i = 0 := by
    have := D_le_bank h hA i
    rw [hb0, ha0, add_zero, zero_div] at this
    exact le_antisymm this (h.D_nonneg i)
  exact ⟨hb0, ha0, hD0, h.shortfall_null i hD0 hb0, by rw [hb0, mul_zero]⟩

/-- In a positive row of an enlarged bank, the baseline shortfall in bank units is at most
`(16 N + 4)/K + σ + 10 e` (lines 658–660). -/
theorem baseline_ratio_le (h : FinHyp k t e sigma b D s₀) (hA : AnchorSpec k t b D vA i₀)
    (hB : ∀ i, b i + vA i ≤ vBank i) {i : Fin k} (hpos : 0 < vBank i) :
    ((16 * (N_slots k : ℝ) + 4) * D i + sigma * b i + 10 * e * b i) / vBank i ≤
      (16 * (N_slots k : ℝ) + 4) / K_scale k + sigma + 10 * e := by
  have hK := K_pos h.two_le
  have hD : D i ≤ vBank i / K_scale k :=
    (D_le_bank h hA i).trans (div_le_div_of_nonneg_right (hB i) hK.le)
  have hc : 0 ≤ 16 * (N_slots k : ℝ) + 4 := by have := N_slots_pos h.two_le; linarith
  have hbv : b i ≤ vBank i := by linarith [hB i, hA.nonneg i]
  have e1 : (16 * (N_slots k : ℝ) + 4) / K_scale k * vBank i =
      (16 * (N_slots k : ℝ) + 4) * (vBank i / K_scale k) := by ring
  rw [div_le_iff₀ hpos]
  have h1 := mul_le_mul_of_nonneg_left hD hc
  have h2 := mul_le_mul_of_nonneg_left hbv h.sigma_nonneg
  have h3 := mul_le_mul_of_nonneg_left hbv (by linarith [h.e_nonneg] : 0 ≤ 10 * e)
  linarith

/-- `(16 N + 4)/K + σ + 10 e < N^{-500}` (line 660). -/
theorem baseline_bound_lt (h : FinHyp k t e sigma b D s₀) :
    (16 * (N_slots k : ℝ) + 4) / K_scale k + sigma + 10 * e < NinvPow k 500 := by
  have hk := h.two_le
  have h1 : (16 * (N_slots k : ℝ) + 4) / K_scale k = 16 * NinvPow k 599 + 4 * NinvPow k 600 := by
    rw [div_eq_mul_inv, K_inv, add_mul, mul_assoc, N_mul_NinvPow hk (a := 600) (b := 599) rfl]
  have a1 := NinvPow_succ_le hk (a := 599) (b := 500) (by norm_num)
  have a2 := NinvPow_succ_le hk (a := 600) (b := 500) (by norm_num)
  have a3 := h.sigma_le.trans (NinvPow_succ_le hk (a := 510) (b := 500) (by norm_num))
  have a4 : e ≤ NinvPow k 500 / 2000 :=
    h.e_le_t.trans (h.t_le.trans (NinvPow_succ_le hk (a := 1200) (b := 500) (by norm_num)))
  have a5 := NinvPow_pos hk 500
  rw [h1]
  linarith

/-- The baseline shortfall after the backup switch, plus the `10 e b_i` from moving parents, is
below `N^{-500}` in the units of any enlarged bank containing `B ∪ A` (lines 653–660). -/
theorem baseline_shortfall_lt (h : FinHyp k t e sigma b D s₀) (hA : AnchorSpec k t b D vA i₀)
    (hB : ∀ i, b i + vA i ≤ vBank i) {s₁ : Fin k → ℝ} (hs : ∀ i, s₁ i ≤ s₀ i + 4 * D i)
    {i : Fin k} (hpos : 0 < vBank i) :
    (s₁ i + 10 * e * b i) / vBank i < NinvPow k 500 := by
  refine lt_of_le_of_lt ?_ ((baseline_ratio_le h hA hB hpos).trans_lt (baseline_bound_lt h))
  apply div_le_div_of_nonneg_right _ hpos.le
  linarith [h.switch_le hs i]

end Bank

end Baseline

/-! ## Supported shortfalls

A buyer's row `T` lists her values of the labels in the units of the current bank. Under credits
`p`, her supported shortfall at her matched label `m` is at most `E` when no label beats `m` by
more than `E` after the credits are added (Section 1, lines 71–79). -/

section Shortfall

variable {k : ℕ}

/-- Row `T` with credits `p` has supported shortfall at most `E` at the matched label `m`. -/
def ShortfallLE (T p : Fin k → ℝ) (m : Fin k) (E : ℝ) : Prop :=
  ∀ j, T j + p j ≤ T m + p m + E

lemma ShortfallLE.mono {T p : Fin k → ℝ} {m : Fin k} {E E' : ℝ} (h : ShortfallLE T p m E)
    (hE : E ≤ E') : ShortfallLE T p m E' :=
  fun j => (h j).trans (by linarith)

/-- If the values plus credits of the labels change by `Δ`, and no label gains more than `δ`
over the matched label, the supported shortfall grows by at most `δ`. -/
theorem ShortfallLE.perturb {T p T' p' Δ : Fin k → ℝ} {m : Fin k} {E δ : ℝ}
    (h : ShortfallLE T p m E) (hΔ : ∀ j, T' j + p' j = T j + p j + Δ j)
    (hδ : ∀ j, Δ j - Δ m ≤ δ) : ShortfallLE T' p' m (E + δ) := by
  intro j
  have h1 := h j
  have h2 := hΔ j
  have h3 := hΔ m
  have h4 := hδ j
  linarith

end Shortfall

/-! ## The error bounds for a split -/

section SplitError

variable {k : ℕ}

/-- `1 / (1000 k^2) = 1000 N^{-2}`. -/
lemma split_beta_eq (hk : 2 ≤ k) (s d : ℝ) :
    s * d / (1000 * (k : ℝ) ^ 2) = 1000 * NinvPow k 2 * (s * d) := by
  have hk2 : (1000 * (k : ℝ) ^ 2) ≠ 0 := (mul_pos (by norm_num) (pow_pos (k_pos hk) 2)).ne'
  have h1 := ksq_mul_NinvPow hk (a := 2) (b := 0) rfl
  rw [NinvPow_zero] at h1
  rw [div_eq_iff hk2]
  linear_combination (-1000000 * (s * d)) * h1

/-- With a spare and a range of at least `N^{-a}` for `a ≤ 100`, an error below `N^{-(2a+15)}`
is below `τ_k β`, both for separating the null buyers (`β = s/2`) and for a measured split
(`β = s d / (1000 k^2)`). In the latter case `β ≥ N^{-5100}`. -/
lemma split_error (hk : 2 ≤ k) {E s : ℝ} {a : ℕ} (ha : a ≤ 100) (hE : E < NinvPow k (2 * a + 15))
    (hs : NinvPow k a ≤ s) :
    E < tau k * (s / 2) ∧ ∀ d, NinvPow k a ≤ d →
      NinvPow k 5100 ≤ s * d / (1000 * (k : ℝ) ^ 2) ∧
        E < tau k * (s * d / (1000 * (k : ℝ) ^ 2)) := by
  rw [tau_eq]
  have p12 := NinvPow_pos hk 12
  have pa := NinvPow_pos hk a
  have m1 : NinvPow k 12 * NinvPow k a = NinvPow k (12 + a) := NinvPow_mul k rfl
  have a1 := NinvPow_succ_le hk (a := 2 * a + 15) (b := 12 + a) (by omega)
  have p1 := NinvPow_pos hk (12 + a)
  have hs' := mul_le_mul_of_nonneg_left hs p12.le
  refine ⟨by nlinarith, fun d hd => ?_⟩
  rw [split_beta_eq hk]
  have m2 : NinvPow k a * NinvPow k a = NinvPow k (2 * a) := NinvPow_mul k (by ring)
  have m3 : NinvPow k 2 * NinvPow k (2 * a) = NinvPow k (2 * a + 2) := NinvPow_mul k (by ring)
  have m4 : NinvPow k 12 * NinvPow k (2 * a + 2) = NinvPow k (2 * a + 14) := NinvPow_mul k (by ring)
  have hsd : NinvPow k (2 * a) ≤ s * d := by
    rw [← m2]; exact mul_le_mul hs hd pa.le (pa.le.trans hs)
  have p2 := NinvPow_pos hk 2
  have hb : 1000 * NinvPow k (2 * a + 2) ≤ 1000 * NinvPow k 2 * (s * d) := by
    rw [← m3]; nlinarith
  have a2 := NinvPow_anti hk (a := 5100) (b := 2 * a + 2) (by omega)
  have a3 := NinvPow_succ_le hk (a := 2 * a + 15) (b := 2 * a + 14) (by omega)
  have p3 := NinvPow_pos hk (2 * a + 2)
  have p4 := NinvPow_pos hk (2 * a + 14)
  refine ⟨by linarith, ?_⟩
  have := mul_le_mul_of_nonneg_left hb p12.le
  nlinarith

end SplitError

/-! ## 2. One crop (lines 666–673) -/

section OneCrop

variable {k : ℕ}

/-- The rows that are positive on `B ∪ A`. -/
noncomputable def posBA (b vA : Fin k → ℝ) : Finset (Fin k) :=
  univ.filter fun i => 0 < b i + vA i

lemma mem_posBA {b vA : Fin k → ℝ} {i : Fin k} : i ∈ posBA b vA ↔ 0 < b i + vA i := by
  simp [posBA]

/-- The proportion `x_i` of the anchor `A` in `B ∪ A`. -/
noncomputable def xA (b vA : Fin k → ℝ) (i : Fin k) : ℝ := vA i / (b i + vA i)

variable {b vA : Fin k → ℝ}

lemma xA_nonneg {i : Fin k} (hb : 0 ≤ b i) (ha : 0 ≤ vA i) : 0 ≤ xA b vA i :=
  div_nonneg ha (add_nonneg hb ha)

lemma xA_le_one {i : Fin k} (hb : 0 ≤ b i) (ha : 0 ≤ vA i) : xA b vA i ≤ 1 := by
  unfold xA
  rcases (add_nonneg hb ha).eq_or_lt with h | h
  · rw [← h, div_zero]; norm_num
  · rw [div_le_one h]; linarith

/-- The last marker is positive on `B ∪ A`. -/
lemma last_mem_posBA {t : ℝ} {D : Fin k → ℝ} {i₀ : Fin k} (hA : AnchorSpec k t b D vA i₀)
    (hk : 2 ≤ k) (ht : 0 < t) (hb : ∀ i, 0 ≤ b i) : i₀ ∈ posBA b vA := by
  rw [mem_posBA]
  linarith [hA.last_pos hk ht hb, hb i₀]

/-- A minimum and a maximum of a function on a nonempty finite set of rows. -/
lemma exists_argmin {s : Finset (Fin k)} (hs : s.Nonempty) (f : Fin k → ℝ) :
    ∃ i ∈ s, ∀ j ∈ s, f i ≤ f j :=
  Finset.exists_min_image s f hs

lemma exists_argmax {s : Finset (Fin k)} (hs : s.Nonempty) (f : Fin k → ℝ) :
    ∃ i ∈ s, ∀ j ∈ s, f j ≤ f i :=
  Finset.exists_max_image s f hs

/-- The credit `x_min` on the label held by a buyer of minimum proportion (line 668). -/
noncomputable def oneCropCredit (M : Fin k → Fin k) (imin : Fin k) (xmin : ℝ) (ℓ : Fin k) : ℝ :=
  if ℓ = M imin then xmin else 0

/-- A row after withdrawing `A` from the label `M imin`. That label loses the row's
proportion `x` of the crop. -/
noncomputable def oneCropTable (M : Fin k → Fin k) (imin : Fin k) (x : ℝ) (T : Fin k → ℝ)
    (j : Fin k) : ℝ :=
  T j - if j = M imin then x else 0

/-- The credits total `x_min`, so the unspent rate is `1 - x_min`. -/
lemma oneCropCredit_sum (M : Fin k → Fin k) (imin : Fin k) (xmin : ℝ) :
    ∑ ℓ, oneCropCredit M imin xmin ℓ = xmin := by
  simp [oneCropCredit]

/-- The holder of minimum proportion loses `x_min` on her label and gains the credit `x_min`,
so her label is unchanged (line 668). -/
lemma oneCrop_holder_net (M : Fin k → Fin k) (imin : Fin k) (T p : Fin k → ℝ) :
    oneCropTable M imin (xA b vA imin) T (M imin) +
        (p (M imin) + oneCropCredit M imin (xA b vA imin) (M imin)) =
      T (M imin) + p (M imin) := by
  simp [oneCropTable, oneCropCredit]

/-- The other labels lose nothing and gain nothing. -/
lemma oneCrop_other_net (M : Fin k → Fin k) (imin : Fin k) (x xmin : ℝ) (T p : Fin k → ℝ)
    {j : Fin k} (hj : j ≠ M imin) :
    oneCropTable M imin x T j + (p j + oneCropCredit M imin xmin j) = T j + p j := by
  simp [oneCropTable, oneCropCredit, hj]

/-- Every other positive buyer sees the label `M imin` lose `x_i ≥ x_min` and gain `x_min`,
a net change `x_min - x_i ≤ 0` (line 669). -/
lemma oneCrop_rival_net (M : Fin k → Fin k) (imin : Fin k) (T p : Fin k → ℝ) {i : Fin k}
    (hmin : xA b vA imin ≤ xA b vA i) :
    oneCropTable M imin (xA b vA i) T (M imin) +
        (p (M imin) + oneCropCredit M imin (xA b vA imin) (M imin)) -
        (T (M imin) + p (M imin)) = xA b vA imin - xA b vA i ∧
      xA b vA imin - xA b vA i ≤ 0 := by
  refine ⟨by simp [oneCropTable, oneCropCredit]; ring, by linarith⟩

/-- Withdrawing `A` with the credit `x_min` keeps every positive buyer's supported shortfall
(lines 667–669). The holder of minimum proportion is restored exactly, and everybody else can only
gain. -/
theorem oneCrop_shortfall {M : Fin k → Fin k} (hM : Function.Injective M) {imin : Fin k}
    (hmin : ∀ i ∈ posBA b vA, xA b vA imin ≤ xA b vA i) {i : Fin k} (hi : i ∈ posBA b vA)
    {T p : Fin k → ℝ} {E : ℝ} (hT : ShortfallLE T p (M i) E) :
    ShortfallLE (oneCropTable M imin (xA b vA i) T)
      (fun j => p j + oneCropCredit M imin (xA b vA imin) j) (M i) E := by
  have key := hT.perturb (T' := oneCropTable M imin (xA b vA i) T)
    (p' := fun j => p j + oneCropCredit M imin (xA b vA imin) j)
    (Δ := fun j => if j = M imin then xA b vA imin - xA b vA i else 0) (δ := 0) ?_ ?_
  · simpa using key
  · intro j
    by_cases hj : j = M imin
    · simp only [oneCropTable, oneCropCredit, hj, ite_true]; ring
    · simp [oneCropTable, oneCropCredit, hj]
  · intro j
    have hle := hmin i hi
    have hm : (if M i = M imin then xA b vA imin - xA b vA i else 0) = 0 := by
      by_cases h' : M i = M imin
      · rw [hM h']; simp
      · simp [h']
    simp only [hm, sub_zero]
    split_ifs <;> linarith

/-- The unspent rate `s = 1 - x_min` is at least the range `x_max - x_min` (line 670). -/
lemma oneCrop_unspent {imin imax : Fin k} (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ vA i) :
    xA b vA imax - xA b vA imin ≤ 1 - xA b vA imin := by
  linarith [xA_le_one (hb imax) (ha imax)]

/-- If the error is below `N^{-500}` and the spare is at least `N^{-100}`, then the error is
below `τ_k β`, both for separating the null buyers with `β = s/2` and for a measured split with
`β = s d / (1000 k^2)` on a range `d ≥ N^{-100}`. In the latter case `β ≥ N^{-5100}`. -/
lemma oneCrop_error (hk : 2 ≤ k) {E s : ℝ} (hE : E < NinvPow k 500) (hs : NinvPow k 100 ≤ s) :
    E < tau k * (s / 2) ∧ ∀ d, NinvPow k 100 ≤ d →
      NinvPow k 5100 ≤ s * d / (1000 * (k : ℝ) ^ 2) ∧ E < tau k * (s * d / (1000 * (k : ℝ) ^ 2)) :=
  split_error hk (a := 100) le_rfl (hE.trans_le (NinvPow_anti hk (by norm_num))) hs

/-- **One crop** (lines 666–673). Suppose the proportion `x` of `A` in `B ∪ A` has range at least
`N^{-100}` on the positive rows, attained by `imin` and `imax`. Move the anchor parent to the label
`M imin` held by a buyer of minimum proportion, withdraw `A`, and credit `x_min` to that label.
Then every positive buyer keeps her supported shortfall `E_i < N^{-500}`, the unspent rate
`s = 1 - x_min` is at least `N^{-100}`, and the error is below `τ_k β` both for separating the null
buyers (`β = s/2`) and for a measured split on `A` (`β = s (x_max - x_min) / (1000 k^2)`, which
is at least `N^{-5100}`). -/
theorem one_crop {M : Fin k → Fin k} (hM : Function.Injective M) (hk : 2 ≤ k)
    (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ vA i) {imin imax : Fin k}
    (hmin : ∀ i ∈ posBA b vA, xA b vA imin ≤ xA b vA i)
    (hrange : NinvPow k 100 ≤ xA b vA imax - xA b vA imin)
    {T : Fin k → Fin k → ℝ} {p E : Fin k → ℝ} (hE : ∀ i ∈ posBA b vA, E i < NinvPow k 500)
    (hT : ∀ i ∈ posBA b vA, ShortfallLE (T i) p (M i) (E i)) :
    (∀ i ∈ posBA b vA, ShortfallLE (oneCropTable M imin (xA b vA i) (T i))
        (fun j => p j + oneCropCredit M imin (xA b vA imin) j) (M i) (E i)) ∧
      1 - ∑ ℓ, oneCropCredit M imin (xA b vA imin) ℓ = 1 - xA b vA imin ∧
      NinvPow k 100 ≤ 1 - xA b vA imin ∧
      ∀ i ∈ posBA b vA,
        ((posBA b vA).card < k → E i < tau k * ((1 - xA b vA imin) / 2)) ∧
        ((posBA b vA).card = k →
          NinvPow k 5100 ≤
              (1 - xA b vA imin) * (xA b vA imax - xA b vA imin) / (1000 * (k : ℝ) ^ 2) ∧
            E i < tau k * ((1 - xA b vA imin) * (xA b vA imax - xA b vA imin) /
              (1000 * (k : ℝ) ^ 2))) := by
  have hs : NinvPow k 100 ≤ 1 - xA b vA imin := hrange.trans (oneCrop_unspent hb ha)
  have key : ∀ i ∈ posBA b vA,
      ((posBA b vA).card < k → E i < tau k * ((1 - xA b vA imin) / 2)) ∧
      ((posBA b vA).card = k →
        NinvPow k 5100 ≤ (1 - xA b vA imin) * (xA b vA imax - xA b vA imin) / (1000 * (k : ℝ) ^ 2) ∧
          E i < tau k * ((1 - xA b vA imin) * (xA b vA imax - xA b vA imin) /
            (1000 * (k : ℝ) ^ 2))) :=
    fun i hi => ⟨fun _ => (oneCrop_error hk (hE i hi) hs).1,
      fun _ => (oneCrop_error hk (hE i hi) hs).2 _ hrange⟩
  exact ⟨fun i hi => oneCrop_shortfall hM hmin hi (hT i hi), by rw [oneCropCredit_sum], hs, key⟩

end OneCrop

/-! ## 3. Two crops (lines 674–689) -/

section TwoCrops

variable {k : ℕ} {b vA vR : Fin k → ℝ}

/-- The rows that are positive on `B ∪ A ∪ R`. -/
noncomputable def posBAR (b vA vR : Fin k → ℝ) : Finset (Fin k) :=
  univ.filter fun i => 0 < b i + vA i + vR i

lemma mem_posBAR {i : Fin k} : i ∈ posBAR b vA vR ↔ 0 < b i + vA i + vR i := by
  simp [posBAR]

/-- The proportion `z_i` of the companion `R` in `B ∪ A ∪ R`. -/
noncomputable def zR (b vA vR : Fin k → ℝ) (i : Fin k) : ℝ := vR i / (b i + vA i + vR i)

/-- The proportion of the anchor `A` in `B ∪ A ∪ R`. -/
noncomputable def yA (b vA vR : Fin k → ℝ) (i : Fin k) : ℝ := vA i / (b i + vA i + vR i)

lemma posBA_subset_posBAR (hR : ∀ i, 0 ≤ vR i) : posBA b vA ⊆ posBAR b vA vR := by
  intro i hi
  rw [mem_posBA] at hi
  rw [mem_posBAR]
  linarith [hR i]

lemma zR_nonneg {i : Fin k} (hb : 0 ≤ b i) (ha : 0 ≤ vA i) (hr : 0 ≤ vR i) :
    0 ≤ zR b vA vR i :=
  div_nonneg hr (by linarith)

lemma zR_le_one {i : Fin k} (hb : 0 ≤ b i) (ha : 0 ≤ vA i) (hr : 0 ≤ vR i) :
    zR b vA vR i ≤ 1 := by
  unfold zR
  rcases (show (0 : ℝ) ≤ b i + vA i + vR i by linarith).eq_or_lt with h | h
  · rw [← h, div_zero]; norm_num
  · rw [div_le_one h]; linarith

/-- `z_{i₀} = x_{i₀} / (1 + x_{i₀}) ≤ 1/2` when `R` has the same value to `i₀` as `A` (line 677). -/
theorem zR_last {i₀ : Fin k} (hb : 0 ≤ b i₀) (ha : 0 ≤ vA i₀) (hpos : 0 < b i₀ + vA i₀)
    (hR : vR i₀ = vA i₀) :
    zR b vA vR i₀ = xA b vA i₀ / (1 + xA b vA i₀) ∧ zR b vA vR i₀ ≤ 1 / 2 := by
  unfold zR xA
  rw [hR]
  have h1 : b i₀ + vA i₀ ≠ 0 := hpos.ne'
  have h2 : 0 < b i₀ + vA i₀ + vA i₀ := by linarith
  constructor
  · field_simp
  · rw [div_le_iff₀ h2]; linarith

/-- On a row positive on `B ∪ A`, the companion's value in `B ∪ A` units is `z/(1 - z)`. -/
lemma ratio_eq_zR {i : Fin k} (hpos : 0 < b i + vA i) (hr : 0 ≤ vR i) :
    vR i / (b i + vA i) = zR b vA vR i / (1 - zR b vA vR i) := by
  unfold zR
  have h1 : b i + vA i + vR i ≠ 0 := by linarith
  have h2 : 1 - vR i / (b i + vA i + vR i) = (b i + vA i) / (b i + vA i + vR i) := by
    field_simp; ring
  rw [h2, div_div_div_cancel_right₀ h1]

/-- The proportion of `A` in `B ∪ A ∪ R` differs from `x_{i₀}(1 - z_i)` by at most `δ` when `x`
stays within `δ` of `x_{i₀}` on `B ∪ A` (lines 680–682). It equals `x_i (1 - z_i)` on the old
positive rows, and a newly positive row has `z_i = 1` and values `A` at zero. -/
theorem yA_close {i₀ : Fin k} (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ vA i) (hr : ∀ i, 0 ≤ vR i)
    {δ : ℝ} (hδ : 0 ≤ δ) (hx : ∀ i ∈ posBA b vA, |xA b vA i - xA b vA i₀| ≤ δ) {i : Fin k}
    (hi : i ∈ posBAR b vA vR) :
    |yA b vA vR i - xA b vA i₀ * (1 - zR b vA vR i)| ≤ δ := by
  rw [mem_posBAR] at hi
  by_cases hP : i ∈ posBA b vA
  · have hP' := mem_posBA.mp hP
    have e1 : yA b vA vR i - xA b vA i₀ * (1 - zR b vA vR i) =
        (xA b vA i - xA b vA i₀) * ((b i + vA i) / (b i + vA i + vR i)) := by
      unfold yA zR xA
      have h1 : b i + vA i ≠ 0 := hP'.ne'
      have h2 : b i + vA i + vR i ≠ 0 := hi.ne'
      field_simp
      ring
    have h3 : |(b i + vA i) / (b i + vA i + vR i)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg hP'.le hi.le), div_le_one hi]
      linarith [hr i]
    rw [e1, abs_mul]
    calc |xA b vA i - xA b vA i₀| * |(b i + vA i) / (b i + vA i + vR i)| ≤ δ * 1 :=
          mul_le_mul (hx i hP) h3 (abs_nonneg _) hδ
      _ = δ := mul_one δ
  · have hP' : ¬ 0 < b i + vA i := fun h => hP (mem_posBA.mpr h)
    have hb0 : b i = 0 := by linarith [hb i, ha i]
    have ha0 : vA i = 0 := by linarith [hb i, ha i]
    have hr0 : 0 < vR i := by linarith
    have e1 : yA b vA vR i - xA b vA i₀ * (1 - zR b vA vR i) = 0 := by
      unfold yA zR
      rw [hb0, ha0, zero_add, zero_add, zero_div, div_self hr0.ne']
      ring
    rw [e1, abs_zero]
    exact hδ

/-- The credits of the two-crop withdrawal, `c_A` on the label `M izmax` and `c_R` on `M izmin`. -/
noncomputable def twoCropCredit (M : Fin k → Fin k) (izmax izmin : Fin k) (cA cR : ℝ)
    (ℓ : Fin k) : ℝ :=
  (if ℓ = M izmax then cA else 0) + (if ℓ = M izmin then cR else 0)

/-- A row after withdrawing `A` from the label `M izmax` and `R` from the label `M izmin`. The row
values them at `y` and `z` in the units of `B ∪ A ∪ R`. -/
noncomputable def twoCropTable (M : Fin k → Fin k) (izmax izmin : Fin k) (y z : ℝ)
    (T : Fin k → ℝ) (j : Fin k) : ℝ :=
  T j - (if j = M izmax then y else 0) - (if j = M izmin then z else 0)

lemma twoCropCredit_sum (M : Fin k → Fin k) (izmax izmin : Fin k) (cA cR : ℝ) :
    ∑ ℓ, twoCropCredit M izmax izmin cA cR ℓ = cA + cR := by
  simp [twoCropCredit, Finset.sum_add_distrib]

/-- A range of at least `N^{-20}` makes the two extreme rows, and so their labels, distinct
(line 678). -/
lemma twoCrop_ne {M : Fin k → Fin k} (hM : Function.Injective M) {izmax izmin : Fin k} {δ : ℝ}
    (hδ : 0 < δ) (hz : δ ≤ zR b vA vR izmax - zR b vA vR izmin) :
    izmax ≠ izmin ∧ M izmax ≠ M izmin := by
  have hne : izmax ≠ izmin := by
    rintro rfl
    linarith
  exact ⟨hne, fun h => hne (hM h)⟩

/-- Both credits are nonnegative. -/
lemma twoCrop_credits_nonneg {i₀ izmax izmin : Fin k} (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ vA i)
    (hr : ∀ i, 0 ≤ vR i) :
    0 ≤ xA b vA i₀ * (1 - zR b vA vR izmax) ∧ 0 ≤ zR b vA vR izmin := by
  have h1 := zR_le_one (vR := vR) (hb izmax) (ha izmax) (hr izmax)
  exact ⟨mul_nonneg (xA_nonneg (hb i₀) (ha i₀)) (by linarith),
    zR_nonneg (hb izmin) (ha izmin) (hr izmin)⟩

/-- At least `z_max - z_min` remains unspent (line 685):
`1 - c_A - c_R = (1 - z_max) - x_{i₀}(1 - z_max) + (z_max - z_min) ≥ z_max - z_min`. -/
lemma twoCrop_unspent {x₀ zmax zmin : ℝ} (hx : x₀ ≤ 1) (hz : zmax ≤ 1) :
    1 - x₀ * (1 - zmax) - zmin = (1 - zmax) - x₀ * (1 - zmax) + (zmax - zmin) ∧
      zmax - zmin ≤ 1 - x₀ * (1 - zmax) - zmin := by
  refine ⟨by ring, ?_⟩
  nlinarith

/-- The credits compensate the holders and overcompensate nobody by more than `δ`
(lines 683–684). Here `c_A = x_{i₀}(1 - z_max)` and `c_R = z_min`. -/
theorem twoCrop_compensation {i₀ izmax izmin : Fin k} (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ vA i)
    (hr : ∀ i, 0 ≤ vR i) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ i ∈ posBA b vA, |xA b vA i - xA b vA i₀| ≤ δ)
    (hmax : ∀ i ∈ posBAR b vA vR, zR b vA vR i ≤ zR b vA vR izmax)
    (hzmax : izmax ∈ posBAR b vA vR) :
    |yA b vA vR izmax - xA b vA i₀ * (1 - zR b vA vR izmax)| ≤ δ ∧
      (∀ i ∈ posBAR b vA vR, xA b vA i₀ * (1 - zR b vA vR izmax) - yA b vA vR i ≤ δ) ∧
      (∀ i ∈ posBAR b vA vR, (∀ j ∈ posBAR b vA vR, zR b vA vR izmin ≤ zR b vA vR j) →
        zR b vA vR izmin - zR b vA vR i ≤ 0) := by
  refine ⟨yA_close hb ha hr hδ hx hzmax, fun i hi => ?_, fun i hi hmin => by linarith [hmin i hi]⟩
  have h1 := abs_le.mp (yA_close hb ha hr hδ hx hi)
  have h2 := hmax i hi
  have h3 := xA_nonneg (hb i₀) (ha i₀)
  have h4 := mul_le_mul_of_nonneg_left (show 1 - zR b vA vR izmax ≤ 1 - zR b vA vR i by linarith) h3
  linarith [h1.1]

/-- Withdrawing `A` and `R` with the credits `c_A` and `c_R` raises every positive buyer's
supported shortfall in `B ∪ A ∪ R` units by at most `2 δ` (lines 683–684). -/
theorem twoCrop_shortfall {M : Fin k → Fin k} (hM : Function.Injective M) {i₀ izmax izmin : Fin k}
    (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ vA i) (hr : ∀ i, 0 ≤ vR i) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ i ∈ posBA b vA, |xA b vA i - xA b vA i₀| ≤ δ)
    (hmax : ∀ i ∈ posBAR b vA vR, zR b vA vR i ≤ zR b vA vR izmax)
    (hmin : ∀ i ∈ posBAR b vA vR, zR b vA vR izmin ≤ zR b vA vR i)
    (hzmax : izmax ∈ posBAR b vA vR) (hne : M izmax ≠ M izmin)
    {i : Fin k} (hi : i ∈ posBAR b vA vR) {T p : Fin k → ℝ} {E : ℝ}
    (hT : ShortfallLE T p (M i) E) :
    ShortfallLE (twoCropTable M izmax izmin (yA b vA vR i) (zR b vA vR i) T)
      (fun j => p j + twoCropCredit M izmax izmin (xA b vA i₀ * (1 - zR b vA vR izmax))
        (zR b vA vR izmin) j) (M i) (E + 2 * δ) := by
  obtain ⟨c1, c2, c3⟩ := twoCrop_compensation hb ha hr hδ hx hmax hzmax (izmin := izmin)
  set cA := xA b vA i₀ * (1 - zR b vA vR izmax) with hcA
  set cR := zR b vA vR izmin with hcR
  set Δ : Fin k → ℝ := fun j => (if j = M izmax then cA - yA b vA vR i else 0) +
    (if j = M izmin then cR - zR b vA vR i else 0) with hΔ
  have key := hT.perturb (T' := twoCropTable M izmax izmin (yA b vA vR i) (zR b vA vR i) T)
    (p' := fun j => p j + twoCropCredit M izmax izmin cA cR j) (Δ := Δ) (δ := 2 * δ) ?_ ?_
  · exact key
  · intro j
    simp only [twoCropTable, twoCropCredit, hΔ]
    split_ifs <;> ring
  · intro j
    have up : Δ j ≤ δ := by
      have u1 := c2 i hi
      have u2 := c3 i hi hmin
      simp only [hΔ]
      split_ifs <;> linarith
    have low : -δ ≤ Δ (M i) := by
      simp only [hΔ]
      by_cases h1 : M i = M izmax
      · have hii : i = izmax := hM h1
        have h2 : ¬ M i = M izmin := by rw [h1]; exact hne
        rw [ite_eq_left h1, ite_eq_right h2, hii]
        linarith [(abs_le.mp c1).2]
      · by_cases h2 : M i = M izmin
        · have hii : i = izmin := hM h2
          rw [ite_eq_right h1, ite_eq_left h2, hii]
          linarith
        · rw [ite_eq_right h1, ite_eq_right h2]
          linarith
    linarith

/-- **Two crops** (lines 674–689). Suppose `x` has range below `N^{-100}` on the rows positive on
`B ∪ A`, and that the proportion `z` of a companion `R` (with `v_{i₀}(R) = v_{i₀}(A)`) in
`B ∪ A ∪ R` has range at least `N^{-20}` on the rows positive there, attained by `izmax` and
`izmin`. Move the parents of `A` and `R` to `M izmax` and `M izmin`, withdraw both crops, and credit
`c_A = x_{i₀}(1 - z_max)` and `c_R = z_min`. Then:
* `z_{i₀} = x_{i₀}/(1 + x_{i₀}) ≤ 1/2`;
* the proportion of `A` is within `N^{-100}` of `x_{i₀}(1 - z_i)` on every positive row;
* the two labels are distinct, both credits are nonnegative, and the unspent rate
  `s = 1 - c_A - c_R` is at least `z_max - z_min ≥ N^{-20}`;
* the credits compensate the holder of `M izmax` within `N^{-100}` and the holder of `M izmin`
  exactly, and overcompensate nobody by more than `N^{-100}`;
* every positive buyer's supported shortfall grows by at most `2 N^{-100}`, so it stays below
  `N^{-500} + 2 N^{-100}`, which is below `τ_k β` both for separating the null buyers (`β = s/2`)
  and for a measured split on `R` (`β = s (z_max - z_min) / (1000 k^2) ≥ N^{-5100}`). -/
theorem two_crops {M : Fin k → Fin k} (hM : Function.Injective M) (hk : 2 ≤ k)
    {i₀ izmax izmin : Fin k} (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ vA i) (hr : ∀ i, 0 ≤ vR i)
    (hi₀ : i₀ ∈ posBA b vA) (hR₀ : vR i₀ = vA i₀)
    (hxr : ∀ i ∈ posBA b vA, ∀ j ∈ posBA b vA, xA b vA i - xA b vA j < NinvPow k 100)
    (hmax : ∀ i ∈ posBAR b vA vR, zR b vA vR i ≤ zR b vA vR izmax)
    (hmin : ∀ i ∈ posBAR b vA vR, zR b vA vR izmin ≤ zR b vA vR i)
    (hzmax : izmax ∈ posBAR b vA vR)
    (hzr : NinvPow k 20 ≤ zR b vA vR izmax - zR b vA vR izmin)
    {T : Fin k → Fin k → ℝ} {p E : Fin k → ℝ}
    (hE : ∀ i ∈ posBAR b vA vR, E i < NinvPow k 500)
    (hT : ∀ i ∈ posBAR b vA vR, ShortfallLE (T i) p (M i) (E i)) :
    (zR b vA vR i₀ = xA b vA i₀ / (1 + xA b vA i₀) ∧ zR b vA vR i₀ ≤ 1 / 2) ∧
      (∀ i ∈ posBAR b vA vR,
        |yA b vA vR i - xA b vA i₀ * (1 - zR b vA vR i)| ≤ NinvPow k 100) ∧
      M izmax ≠ M izmin ∧
      (0 ≤ xA b vA i₀ * (1 - zR b vA vR izmax) ∧ 0 ≤ zR b vA vR izmin) ∧
      (|yA b vA vR izmax - xA b vA i₀ * (1 - zR b vA vR izmax)| ≤ NinvPow k 100 ∧
        ∀ i ∈ posBAR b vA vR, xA b vA i₀ * (1 - zR b vA vR izmax) - yA b vA vR i ≤
          NinvPow k 100 ∧ zR b vA vR izmin - zR b vA vR i ≤ 0) ∧
      NinvPow k 20 ≤
        1 - ∑ ℓ, twoCropCredit M izmax izmin (xA b vA i₀ * (1 - zR b vA vR izmax))
          (zR b vA vR izmin) ℓ ∧
      ∀ i ∈ posBAR b vA vR,
        ShortfallLE (twoCropTable M izmax izmin (yA b vA vR i) (zR b vA vR i) (T i))
          (fun j => p j + twoCropCredit M izmax izmin (xA b vA i₀ * (1 - zR b vA vR izmax))
            (zR b vA vR izmin) j) (M i) (E i + 2 * NinvPow k 100) ∧
        E i + 2 * NinvPow k 100 <
          tau k * ((1 - ∑ ℓ, twoCropCredit M izmax izmin (xA b vA i₀ * (1 - zR b vA vR izmax))
            (zR b vA vR izmin) ℓ) / 2) ∧
        NinvPow k 5100 ≤
          (1 - ∑ ℓ, twoCropCredit M izmax izmin (xA b vA i₀ * (1 - zR b vA vR izmax))
            (zR b vA vR izmin) ℓ) * (zR b vA vR izmax - zR b vA vR izmin) /
            (1000 * (k : ℝ) ^ 2) ∧
        E i + 2 * NinvPow k 100 <
          tau k * ((1 - ∑ ℓ, twoCropCredit M izmax izmin (xA b vA i₀ * (1 - zR b vA vR izmax))
            (zR b vA vR izmin) ℓ) * (zR b vA vR izmax - zR b vA vR izmin) /
            (1000 * (k : ℝ) ^ 2)) := by
  have hpos₀ := mem_posBA.mp hi₀
  have hx : ∀ i ∈ posBA b vA, |xA b vA i - xA b vA i₀| ≤ NinvPow k 100 := fun i hi =>
    abs_le.mpr ⟨by linarith [hxr i₀ hi₀ i hi], (hxr i hi i₀ hi₀).le⟩
  have hδ := (NinvPow_pos hk 100).le
  have hne := (twoCrop_ne hM (NinvPow_pos hk 20) hzr).2
  have hsum := twoCropCredit_sum M izmax izmin (xA b vA i₀ * (1 - zR b vA vR izmax))
    (zR b vA vR izmin)
  have hun := (twoCrop_unspent (xA_le_one (hb i₀) (ha i₀))
    (zR_le_one (vR := vR) (hb izmax) (ha izmax) (hr izmax)) (zmin := zR b vA vR izmin)).2
  have hs : NinvPow k 20 ≤ 1 - ∑ ℓ, twoCropCredit M izmax izmin
      (xA b vA i₀ * (1 - zR b vA vR izmax)) (zR b vA vR izmin) ℓ := by
    rw [hsum]; linarith
  have key : ∀ i ∈ posBAR b vA vR,
      ShortfallLE (twoCropTable M izmax izmin (yA b vA vR i) (zR b vA vR i) (T i))
          (fun j => p j + twoCropCredit M izmax izmin (xA b vA i₀ * (1 - zR b vA vR izmax))
            (zR b vA vR izmin) j) (M i) (E i + 2 * NinvPow k 100) ∧
        E i + 2 * NinvPow k 100 <
          tau k * ((1 - ∑ ℓ, twoCropCredit M izmax izmin (xA b vA i₀ * (1 - zR b vA vR izmax))
            (zR b vA vR izmin) ℓ) / 2) ∧
        NinvPow k 5100 ≤
          (1 - ∑ ℓ, twoCropCredit M izmax izmin (xA b vA i₀ * (1 - zR b vA vR izmax))
            (zR b vA vR izmin) ℓ) * (zR b vA vR izmax - zR b vA vR izmin) /
            (1000 * (k : ℝ) ^ 2) ∧
        E i + 2 * NinvPow k 100 <
          tau k * ((1 - ∑ ℓ, twoCropCredit M izmax izmin (xA b vA i₀ * (1 - zR b vA vR izmax))
            (zR b vA vR izmin) ℓ) * (zR b vA vR izmax - zR b vA vR izmin) /
            (1000 * (k : ℝ) ^ 2)) := by
    intro i hi
    have herr : E i + 2 * NinvPow k 100 < NinvPow k (2 * 20 + 15) := by
      have h1 := NinvPow_succ_le hk (a := 500) (b := 2 * 20 + 15) (by norm_num)
      have h2 := NinvPow_succ_le hk (a := 100) (b := 2 * 20 + 15) (by norm_num)
      have h3 := NinvPow_pos hk (2 * 20 + 15)
      linarith [hE i hi]
    have hsplit := split_error hk (a := 20) (by norm_num) herr hs
    exact ⟨twoCrop_shortfall hM hb ha hr hδ hx hmax hmin hzmax hne hi (hT i hi), hsplit.1,
      (hsplit.2 _ hzr).1, (hsplit.2 _ hzr).2⟩
  have hclose : ∀ i ∈ posBAR b vA vR,
      |yA b vA vR i - xA b vA i₀ * (1 - zR b vA vR i)| ≤ NinvPow k 100 :=
    fun i hi => yA_close hb ha hr hδ hx hi
  obtain ⟨c1, c2, c3⟩ := twoCrop_compensation hb ha hr hδ hx hmax hzmax (izmin := izmin)
  have hcomp : |yA b vA vR izmax - xA b vA i₀ * (1 - zR b vA vR izmax)| ≤ NinvPow k 100 ∧
      ∀ i ∈ posBAR b vA vR, xA b vA i₀ * (1 - zR b vA vR izmax) - yA b vA vR i ≤ NinvPow k 100 ∧
        zR b vA vR izmin - zR b vA vR i ≤ 0 :=
    ⟨c1, fun i hi => ⟨c2 i hi, c3 i hi hmin⟩⟩
  exact ⟨zR_last (hb i₀) (ha i₀) hpos₀ hR₀, hclose, hne, twoCrop_credits_nonneg hb ha hr, hcomp,
    hs, key⟩

end TwoCrops

/-! ## 4. All crops and the exchange (lines 690–711) -/

section AllCrops

variable {k : ℕ} {ι : Type*} [Fintype ι] {b vA : Fin k → ℝ} {vR : ι → Fin k → ℝ}

/-- The value of the full bank `B ∪ A ∪ ⋃_ℓ R_ℓ`. -/
noncomputable def vFull (b vA : Fin k → ℝ) (vR : ι → Fin k → ℝ) (i : Fin k) : ℝ :=
  b i + vA i + ∑ ℓ, vR ℓ i

/-- The rows that are positive on the full bank. -/
noncomputable def posFull (b vA : Fin k → ℝ) (vR : ι → Fin k → ℝ) : Finset (Fin k) :=
  univ.filter fun i => 0 < vFull b vA vR i

lemma mem_posFull {i : Fin k} : i ∈ posFull b vA vR ↔ 0 < vFull b vA vR i := by
  simp [posFull]

omit [Fintype ι] in
/-- When `posBA` has `k` rows, every row is positive (line 698). -/
lemma posBA_eq_univ (hcard : (posBA b vA).card = k) (i : Fin k) : i ∈ posBA b vA := by
  have : posBA b vA = univ := Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_fin])
  rw [this]; exact mem_univ i

/-- The crops: `none` is the anchor `A` and `some ℓ` is the companion `R_ℓ`. -/
def cropVal (vA : Fin k → ℝ) (vR : ι → Fin k → ℝ) : Option ι → Fin k → ℝ
  | none => vA
  | some ℓ => vR ℓ

omit [Fintype ι] in
/-- No row null on `B ∪ A` is positive on a companion, since its first positive companion would
give it `z_i = 1` while `z_{i₀} ≤ 1/2` (line 692). -/
theorem allCrops_null_zero (hk : 2 ≤ k) (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ vA i)
    (hr : ∀ ℓ i, 0 ≤ vR ℓ i) {i₀ : Fin k} (hi₀ : i₀ ∈ posBA b vA) (hR₀ : ∀ ℓ, vR ℓ i₀ = vA i₀)
    (hz : ∀ ℓ, ∀ i ∈ posBAR b vA (vR ℓ), ∀ j ∈ posBAR b vA (vR ℓ),
      zR b vA (vR ℓ) i - zR b vA (vR ℓ) j < NinvPow k 20)
    (ℓ : ι) {i : Fin k} (hi : i ∉ posBA b vA) : vR ℓ i = 0 := by
  by_contra hne
  have hpos : 0 < vR ℓ i := lt_of_le_of_ne (hr ℓ i) (Ne.symm hne)
  have hP : ¬ 0 < b i + vA i := fun h => hi (mem_posBA.mpr h)
  have hb0 : b i = 0 := by linarith [hb i, ha i]
  have ha0 : vA i = 0 := by linarith [hb i, ha i]
  have hiR : i ∈ posBAR b vA (vR ℓ) := mem_posBAR.mpr (by linarith)
  have hi₀R : i₀ ∈ posBAR b vA (vR ℓ) := posBA_subset_posBAR (hr ℓ) hi₀
  have hz1 : zR b vA (vR ℓ) i = 1 := by
    unfold zR
    rw [hb0, ha0, zero_add, zero_add, div_self hpos.ne']
  have hz0 := (zR_last (vR := vR ℓ) (hb i₀) (ha i₀) (mem_posBA.mp hi₀) (hR₀ ℓ)).2
  have h1 := hz ℓ i hiR i₀ hi₀R
  have h20 := NinvPow_succ_le hk (a := 20) (b := 0) (by norm_num)
  rw [NinvPow_zero] at h20
  linarith

/-- The rows positive on the full bank are exactly those positive on `B ∪ A` (line 692). -/
theorem posFull_eq (hk : 2 ≤ k) (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ vA i)
    (hr : ∀ ℓ i, 0 ≤ vR ℓ i) {i₀ : Fin k} (hi₀ : i₀ ∈ posBA b vA) (hR₀ : ∀ ℓ, vR ℓ i₀ = vA i₀)
    (hz : ∀ ℓ, ∀ i ∈ posBAR b vA (vR ℓ), ∀ j ∈ posBAR b vA (vR ℓ),
      zR b vA (vR ℓ) i - zR b vA (vR ℓ) j < NinvPow k 20) :
    posFull b vA vR = posBA b vA := by
  ext i
  rw [mem_posFull]
  unfold vFull
  constructor
  · intro h
    by_contra hP
    have h0 : ∀ ℓ, vR ℓ i = 0 := fun ℓ => allCrops_null_zero hk hb ha hr hi₀ hR₀ hz ℓ hP
    simp only [h0, Finset.sum_const_zero, add_zero] at h
    exact hP (mem_posBA.mpr h)
  · intro h
    have h1 := mem_posBA.mp h
    have h2 : 0 ≤ ∑ ℓ, vR ℓ i := Finset.sum_nonneg fun ℓ _ => hr ℓ i
    linarith

/-- `|a/(1-a) - c/(1-c)| = |a - c| / ((1-a)(1-c)) ≤ 5 |a - c|` when `c ≤ 1/2` and
`|a - c| ≤ 1/10`. -/
lemma ratio_close {a c δ : ℝ} (hc : c ≤ 1 / 2) (hδ : δ ≤ 1 / 10) (hac : |a - c| ≤ δ) :
    |a / (1 - a) - c / (1 - c)| ≤ 5 * δ := by
  have h0 := abs_le.mp hac
  have h1 : 0 < 1 - c := by linarith
  have h2 : 2 / 5 ≤ 1 - a := by linarith
  have h3 : 0 < 1 - a := by linarith
  have h4 : 1 / 5 ≤ (1 - a) * (1 - c) := by nlinarith
  have hp : 0 < (1 - a) * (1 - c) := by linarith
  have e : a / (1 - a) - c / (1 - c) = (a - c) / ((1 - a) * (1 - c)) := by
    field_simp
    ring
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hac
  rw [e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ 5 * δ)]

omit [Fintype ι] in
/-- For each positive row, every companion in `B ∪ A` units has value `z_i/(1 - z_i)`, which is
within `5 N^{-20}` of `x_{i₀} = z_{i₀}/(1 - z_{i₀})` (lines 693–694). -/
theorem companion_ratio_close (hk : 2 ≤ k) (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ vA i)
    (hr : ∀ ℓ i, 0 ≤ vR ℓ i) {i₀ : Fin k} (hi₀ : i₀ ∈ posBA b vA) (hR₀ : ∀ ℓ, vR ℓ i₀ = vA i₀)
    (hz : ∀ ℓ, ∀ i ∈ posBAR b vA (vR ℓ), ∀ j ∈ posBAR b vA (vR ℓ),
      zR b vA (vR ℓ) i - zR b vA (vR ℓ) j < NinvPow k 20)
    (ℓ : ι) {i : Fin k} (hi : i ∈ posBA b vA) :
    vR ℓ i / (b i + vA i) = zR b vA (vR ℓ) i / (1 - zR b vA (vR ℓ) i) ∧
      |vR ℓ i / (b i + vA i) - xA b vA i₀| ≤ 5 * NinvPow k 20 := by
  have hiR := posBA_subset_posBAR (hr ℓ) hi
  have hi₀R := posBA_subset_posBAR (hr ℓ) hi₀
  have e1 := ratio_eq_zR (vR := vR ℓ) (mem_posBA.mp hi) (hr ℓ i)
  have e0 : xA b vA i₀ = zR b vA (vR ℓ) i₀ / (1 - zR b vA (vR ℓ) i₀) := by
    rw [← ratio_eq_zR (vR := vR ℓ) (mem_posBA.mp hi₀) (hr ℓ i₀), hR₀ ℓ]
    rfl
  refine ⟨e1, ?_⟩
  rw [e1, e0]
  have hc := (zR_last (vR := vR ℓ) (hb i₀) (ha i₀) (mem_posBA.mp hi₀) (hR₀ ℓ)).2
  have h20 := NinvPow_succ_le hk (a := 20) (b := 0) (by norm_num)
  rw [NinvPow_zero] at h20
  have h1 := hz ℓ i hiR i₀ hi₀R
  have h2 := hz ℓ i₀ hi₀R i hiR
  exact ratio_close hc (by linarith) (abs_le.mpr ⟨by linarith, h1.le⟩)

omit [Fintype ι] in
/-- In `B ∪ A` units, every crop of a positive row is within `6 N^{-20}` of `x_{i₀}`: the anchor
within `N^{-100}`, and each companion within `5 N^{-20}` (lines 693–695). -/
theorem crop_frac_close (hk : 2 ≤ k) (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ vA i)
    (hr : ∀ ℓ i, 0 ≤ vR ℓ i) {i₀ : Fin k} (hi₀ : i₀ ∈ posBA b vA) (hR₀ : ∀ ℓ, vR ℓ i₀ = vA i₀)
    (hx : ∀ i ∈ posBA b vA, |xA b vA i - xA b vA i₀| ≤ NinvPow k 100)
    (hz : ∀ ℓ, ∀ i ∈ posBAR b vA (vR ℓ), ∀ j ∈ posBAR b vA (vR ℓ),
      zR b vA (vR ℓ) i - zR b vA (vR ℓ) j < NinvPow k 20)
    (o : Option ι) {i : Fin k} (hi : i ∈ posBA b vA) :
    |cropVal vA vR o i / (b i + vA i) - xA b vA i₀| ≤ 6 * NinvPow k 20 := by
  have p20 := NinvPow_pos hk 20
  cases o with
  | none =>
    have h1 := NinvPow_anti hk (a := 100) (b := 20) (by norm_num)
    have h2 := hx i hi
    simp only [cropVal]
    change |xA b vA i - xA b vA i₀| ≤ 6 * NinvPow k 20
    linarith
  | some ℓ =>
    have h1 := (companion_ratio_close hk hb ha hr hi₀ hR₀ hz ℓ hi).2
    simp only [cropVal]
    linarith

/-- Taking all the crops changes each comparison of a positive row by at most `12 N^{-20}` in the
units of the full bank (lines 695–697). -/
theorem crop_diff_le (hk : 2 ≤ k) (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ vA i)
    (hr : ∀ ℓ i, 0 ≤ vR ℓ i) {i₀ : Fin k} (hi₀ : i₀ ∈ posBA b vA) (hR₀ : ∀ ℓ, vR ℓ i₀ = vA i₀)
    (hx : ∀ i ∈ posBA b vA, |xA b vA i - xA b vA i₀| ≤ NinvPow k 100)
    (hz : ∀ ℓ, ∀ i ∈ posBAR b vA (vR ℓ), ∀ j ∈ posBAR b vA (vR ℓ),
      zR b vA (vR ℓ) i - zR b vA (vR ℓ) j < NinvPow k 20)
    (o o' : Option ι) {i : Fin k} (hi : i ∈ posBA b vA) :
    |cropVal vA vR o i / vFull b vA vR i - cropVal vA vR o' i / vFull b vA vR i| ≤
      12 * NinvPow k 20 := by
  have hP := mem_posBA.mp hi
  have hS : 0 ≤ ∑ ℓ, vR ℓ i := Finset.sum_nonneg fun ℓ _ => hr ℓ i
  have hF : 0 < vFull b vA vR i := by unfold vFull; linarith
  have h1 := abs_le.mp (crop_frac_close hk hb ha hr hi₀ hR₀ hx hz o hi)
  have h2 := abs_le.mp (crop_frac_close hk hb ha hr hi₀ hR₀ hx hz o' hi)
  have hdiff : |cropVal vA vR o i / (b i + vA i) - cropVal vA vR o' i / (b i + vA i)| ≤
      12 * NinvPow k 20 := abs_le.mpr ⟨by linarith, by linarith⟩
  have e : cropVal vA vR o i / vFull b vA vR i - cropVal vA vR o' i / vFull b vA vR i =
      (cropVal vA vR o i / (b i + vA i) - cropVal vA vR o' i / (b i + vA i)) *
        ((b i + vA i) / vFull b vA vR i) := by
    field_simp
  have hq : |(b i + vA i) / vFull b vA vR i| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hP.le hF.le), div_le_one hF]
    unfold vFull
    linarith
  rw [e, abs_mul]
  have p20 := NinvPow_pos hk 20
  calc _ ≤ 12 * NinvPow k 20 * 1 := mul_le_mul hdiff hq (abs_nonneg _) (by linarith)
    _ = 12 * NinvPow k 20 := mul_one _

/-- Withdrawing all the prefixes, one crop from each label, raises every positive buyer's
supported shortfall in full bank units by at most `12 N^{-20}` (lines 690–697). -/
theorem allCrops_shortfall (hk : 2 ≤ k) (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ vA i)
    (hr : ∀ ℓ i, 0 ≤ vR ℓ i) {i₀ : Fin k} (hi₀ : i₀ ∈ posBA b vA) (hR₀ : ∀ ℓ, vR ℓ i₀ = vA i₀)
    (hx : ∀ i ∈ posBA b vA, |xA b vA i - xA b vA i₀| ≤ NinvPow k 100)
    (hz : ∀ ℓ, ∀ i ∈ posBAR b vA (vR ℓ), ∀ j ∈ posBAR b vA (vR ℓ),
      zR b vA (vR ℓ) i - zR b vA (vR ℓ) j < NinvPow k 20)
    (crop : Fin k → Option ι) {m : Fin k} {i : Fin k} (hi : i ∈ posBA b vA)
    {T p : Fin k → ℝ} {E : ℝ} (hT : ShortfallLE T p m E) :
    ShortfallLE (fun j => T j - cropVal vA vR (crop j) i / vFull b vA vR i) p m
      (E + 12 * NinvPow k 20) := by
  refine hT.perturb (Δ := fun j => -(cropVal vA vR (crop j) i / vFull b vA vR i))
    (fun j => by ring) (fun j => ?_)
  have := abs_le.mp (crop_diff_le hk hb ha hr hi₀ hR₀ hx hz (crop m) (crop j) hi)
  linarith

omit [Fintype ι] in
/-- `N^{-500} + 12 N^{-20} < τ_k / 2` (line 698). -/
theorem null_sep_bound (hk : 2 ≤ k) : NinvPow k 500 + 12 * NinvPow k 20 < tau k / 2 := by
  rw [tau_eq]
  have h1 := NinvPow_succ_le hk (a := 500) (b := 12) (by norm_num)
  have h2 := NinvPow_succ_le hk (a := 20) (b := 12) (by norm_num)
  have h3 := NinvPow_pos hk 12
  linarith

/-- **All crops** (lines 690–697). Suppose `x` has range below `N^{-100}` on the rows positive on
`B ∪ A`, and every companion `R_ℓ`, with `v_{i₀}(R_ℓ) = v_{i₀}(A)`, has `z` range below
`N^{-20}` on the rows positive on `B ∪ A ∪ R_ℓ`. Then:
* no row null on `B ∪ A` values any companion, so the rows positive on the full bank are exactly
  those positive on `B ∪ A`;
* every companion has value `z_i/(1 - z_i)` in `B ∪ A` units, within `5 N^{-20}` of `x_{i₀}`;
* `N^{-100} + 5 N^{-20} ≤ 12 N^{-20}`, and taking all the crops changes each comparison of a
  positive row by at most `12 N^{-20}` in full bank units;
* every positive buyer's supported shortfall stays below `N^{-500} + 12 N^{-20}`, which is below
  `τ_k / 2`, the error allowed for separating the null buyers. -/
theorem all_crops {M : Fin k → Fin k} (hk : 2 ≤ k) (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ vA i)
    (hr : ∀ ℓ i, 0 ≤ vR ℓ i) {i₀ : Fin k} (hi₀ : i₀ ∈ posBA b vA) (hR₀ : ∀ ℓ, vR ℓ i₀ = vA i₀)
    (hxr : ∀ i ∈ posBA b vA, ∀ j ∈ posBA b vA, xA b vA i - xA b vA j < NinvPow k 100)
    (hzr : ∀ ℓ, ∀ i ∈ posBAR b vA (vR ℓ), ∀ j ∈ posBAR b vA (vR ℓ),
      zR b vA (vR ℓ) i - zR b vA (vR ℓ) j < NinvPow k 20)
    (crop : Fin k → Option ι) {T : Fin k → Fin k → ℝ} {p E : Fin k → ℝ}
    (hE : ∀ i ∈ posBA b vA, E i < NinvPow k 500)
    (hT : ∀ i ∈ posBA b vA, ShortfallLE (T i) p (M i) (E i)) :
    ((∀ ℓ, ∀ i ∉ posBA b vA, vR ℓ i = 0) ∧ posFull b vA vR = posBA b vA) ∧
      (∀ ℓ, ∀ i ∈ posBA b vA,
        vR ℓ i / (b i + vA i) = zR b vA (vR ℓ) i / (1 - zR b vA (vR ℓ) i) ∧
          |vR ℓ i / (b i + vA i) - xA b vA i₀| ≤ 5 * NinvPow k 20) ∧
      NinvPow k 100 + 5 * NinvPow k 20 ≤ 12 * NinvPow k 20 ∧
      (∀ o o' : Option ι, ∀ i ∈ posBA b vA,
        |cropVal vA vR o i / vFull b vA vR i - cropVal vA vR o' i / vFull b vA vR i| ≤
          12 * NinvPow k 20) ∧
      ∀ i ∈ posBA b vA,
        ShortfallLE (fun j => T i j - cropVal vA vR (crop j) i / vFull b vA vR i) p (M i)
            (E i + 12 * NinvPow k 20) ∧
          E i + 12 * NinvPow k 20 < NinvPow k 500 + 12 * NinvPow k 20 ∧
          NinvPow k 500 + 12 * NinvPow k 20 < tau k / 2 := by
  have hx : ∀ i ∈ posBA b vA, |xA b vA i - xA b vA i₀| ≤ NinvPow k 100 := fun i hi =>
    abs_le.mpr ⟨by linarith [hxr i₀ hi₀ i hi], (hxr i hi i₀ hi₀).le⟩
  have c1 : (∀ ℓ, ∀ i ∉ posBA b vA, vR ℓ i = 0) ∧ posFull b vA vR = posBA b vA :=
    ⟨fun ℓ i hi => allCrops_null_zero hk hb ha hr hi₀ hR₀ hzr ℓ hi,
      posFull_eq hk hb ha hr hi₀ hR₀ hzr⟩
  have c2 : ∀ ℓ, ∀ i ∈ posBA b vA,
      vR ℓ i / (b i + vA i) = zR b vA (vR ℓ) i / (1 - zR b vA (vR ℓ) i) ∧
        |vR ℓ i / (b i + vA i) - xA b vA i₀| ≤ 5 * NinvPow k 20 :=
    fun ℓ i hi => companion_ratio_close hk hb ha hr hi₀ hR₀ hzr ℓ hi
  have c3 : NinvPow k 100 + 5 * NinvPow k 20 ≤ 12 * NinvPow k 20 := by
    have := NinvPow_anti hk (a := 100) (b := 20) (by norm_num)
    have := NinvPow_pos hk 20
    linarith
  have c4 : ∀ o o' : Option ι, ∀ i ∈ posBA b vA,
      |cropVal vA vR o i / vFull b vA vR i - cropVal vA vR o' i / vFull b vA vR i| ≤
        12 * NinvPow k 20 :=
    fun o o' i hi => crop_diff_le hk hb ha hr hi₀ hR₀ hx hzr o o' hi
  have hnull := null_sep_bound (k := k) hk
  have c5 : ∀ i ∈ posBA b vA,
      ShortfallLE (fun j => T i j - cropVal vA vR (crop j) i / vFull b vA vR i) p (M i)
          (E i + 12 * NinvPow k 20) ∧
        E i + 12 * NinvPow k 20 < NinvPow k 500 + 12 * NinvPow k 20 ∧
        NinvPow k 500 + 12 * NinvPow k 20 < tau k / 2 :=
    fun i hi => ⟨allCrops_shortfall hk hb ha hr hi₀ hR₀ hx hzr crop hi (hT i hi),
      by linarith [hE i hi], hnull⟩
  exact ⟨c1, c2, c3, c4, c5⟩

/-- The total of the credits is at most `k^2 E` when each is at most `k E` (Section 1,
lines 84–86). -/
lemma credits_total_le {p : Fin k → ℝ} {E : ℝ} (hp : ∀ ℓ, p ℓ ≤ k * E) :
    ∑ ℓ, p ℓ ≤ (k : ℝ) ^ 2 * E := by
  calc ∑ ℓ, p ℓ ≤ ∑ _ℓ : Fin k, (k : ℝ) * E := Finset.sum_le_sum fun ℓ _ => hp ℓ
    _ = (k : ℝ) ^ 2 * E := by simp [Finset.sum_const]; ring

/-- A trial of Proposition 1 exchanges two witness subpieces between two labels, which changes
one column by `δ` and another by `-δ` with `|δ| ≤ 1/K`, and moves parents, which changes each
comparison by at most `10 e`. The supported shortfall grows by at most `2/K + 10 e`
(lines 707–709). -/
theorem trial_shortfall {T p w : Fin k → ℝ} {m j₁ j₂ : Fin k} {E δ e K : ℝ}
    (hT : ShortfallLE T p m E) (hδ : |δ| ≤ 1 / K) (hw : ∀ j j', |w j - w j'| ≤ 10 * e) :
    ShortfallLE (fun j => T j + swapShift j₁ j₂ δ j + w j) p m (E + (2 / K + 10 * e)) := by
  refine hT.perturb (Δ := fun j => swapShift j₁ j₂ δ j + w j) (fun j => by ring) (fun j => ?_)
  have h1 := abs_le.mp ((abs_swapShift_le j₁ j₂ δ j).trans hδ)
  have h2 := abs_le.mp ((abs_swapShift_le j₁ j₂ δ m).trans hδ)
  have h3 := abs_le.mp (hw j m)
  have h4 : (2 : ℝ) / K = 1 / K + 1 / K := by ring
  linarith

variable {t e sigma : ℝ} {D s₀ : Fin k → ℝ} {i₀ : Fin k}

/-- The last marker values the full bank at `b_{i₀} + k K D_{i₀}`, since it values the anchor and
each of the `k - 1` companions at `K D_{i₀}` (line 700). -/
theorem vFull_last (hA : AnchorSpec k t b D vA i₀) (hk : 2 ≤ k) (hR₀ : ∀ ℓ, vR ℓ i₀ = vA i₀)
    (hcard : Fintype.card ι = k - 1) :
    vFull b vA vR i₀ = b i₀ + k * K_scale k * D i₀ := by
  unfold vFull
  simp only [hR₀, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega : 1 ≤ k), hA.val_last]
  push_cast
  ring

/-- The selected witness has absolute difference `D_{i₀}/(b_{i₀} + k K D_{i₀}) > t/(1 + k K t)
> t/2` in the last marker's row, in full bank units (lines 699–702). -/
theorem witness_ratio (h : FinHyp k t e sigma b D s₀) (hA : AnchorSpec k t b D vA i₀) :
    t / 2 < t / (1 + k * K_scale k * t) ∧
      t / (1 + k * K_scale k * t) < D i₀ / (b i₀ + k * K_scale k * D i₀) := by
  have hk := h.two_le
  have hK := K_pos hk
  have hkp := k_pos hk
  have ht := h.t_pos
  have hKt : K_scale k * t ≤ NinvPow k 600 := by
    have := mul_le_mul_of_nonneg_left h.t_le hK.le
    rwa [K_mul_NinvPow' hk (a := 1200) (b := 600) rfl] at this
  have hkKt : k * K_scale k * t ≤ 1 / 1000 := by
    have h1 := mul_le_mul_of_nonneg_left hKt hkp.le
    have h2 := k_mul_NinvPow hk (a := 600) (b := 599) rfl
    have h3 := NinvPow_le_one hk 599
    have e1 : (k : ℝ) * K_scale k * t = k * (K_scale k * t) := by ring
    rw [e1]
    linarith
  have hkKt0 : 0 ≤ k * K_scale k * t := by positivity
  have hD : 0 < D i₀ := lt_of_le_of_lt (mul_nonneg ht.le (h.b_nonneg i₀)) hA.marks
  have hden : 0 < b i₀ + k * K_scale k * D i₀ := by
    have := h.b_nonneg i₀
    have : 0 < k * K_scale k * D i₀ := by positivity
    linarith
  constructor
  · exact div_lt_div_of_pos_left ht (by linarith) (by linarith)
  · rw [div_lt_div_iff₀ (by linarith) hden]
    have := hA.marks
    nlinarith

/-- A witness difference vector that vanishes in the reference row and has absolute value
`D_{i₀}/v_{i₀}(B_full)` in the last marker's row has range greater than `g = t/2`
(lines 699–702). -/
theorem witness_range (h : FinHyp k t e sigma b D s₀) (hA : AnchorSpec k t b D vA i₀)
    (hR₀ : ∀ ℓ, vR ℓ i₀ = vA i₀) (hcard : Fintype.card ι = k - 1) (r : Fin k) (w : Fin k → ℝ)
    (hr : w r = 0) (hw : |w i₀| = D i₀ / vFull b vA vR i₀) : ∃ i j, t / 2 < w i - w j := by
  have hgt : t / 2 < |w i₀| := by
    rw [hw, vFull_last hA h.two_le hR₀ hcard]
    exact (witness_ratio h hA).1.trans (witness_ratio h hA).2
  rcases le_or_gt 0 (w i₀) with h0 | h0
  · refine ⟨i₀, r, ?_⟩
    rw [abs_of_nonneg h0] at hgt
    linarith
  · refine ⟨r, i₀, ?_⟩
    rw [abs_of_neg h0] at hgt
    linarith

/-- In full bank units every witness difference is at most `D_i/v_i(B_full) ≤ 1/K`
(line 703). -/
theorem witness_diff_le (h : FinHyp k t e sigma b D s₀) (hA : AnchorSpec k t b D vA i₀)
    (hr : ∀ ℓ i, 0 ≤ vR ℓ i) (i : Fin k) : D i / vFull b vA vR i ≤ 1 / K_scale k := by
  have hK := K_pos h.two_le
  have hS : 0 ≤ ∑ ℓ, vR ℓ i := Finset.sum_nonneg fun ℓ _ => hr ℓ i
  have h1 := D_le_bank h hA i
  rcases (show 0 ≤ vFull b vA vR i by
      unfold vFull; linarith [h.b_nonneg i, hA.nonneg i]).eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; positivity
  · rw [div_le_iff₀ h0, one_div_mul_eq_div]
    refine h1.trans (div_le_div_of_nonneg_right ?_ hK.le)
    unfold vFull
    linarith

/-- Exchanging two witness subpieces whose values to row `i` differ by at most `D_i` changes a
column by at most `1/K` in full bank units (lines 703–708). -/
theorem exchange_delta_le (h : FinHyp k t e sigma b D s₀) (hA : AnchorSpec k t b D vA i₀)
    (hr : ∀ ℓ i, 0 ≤ vR ℓ i) {i : Fin k} {vZ vZ' : ℝ} (hZ : |vZ - vZ'| ≤ D i) :
    |(vZ' - vZ) / vFull b vA vR i| ≤ 1 / K_scale k := by
  have hF : 0 ≤ vFull b vA vR i := by
    have := Finset.sum_nonneg fun ℓ (_ : ℓ ∈ univ) => hr ℓ i
    unfold vFull; linarith [h.b_nonneg i, hA.nonneg i]
  rw [abs_div, abs_of_nonneg hF, abs_sub_comm]
  exact (div_le_div_of_nonneg_right hZ hF).trans (witness_diff_le h hA hr i)

/-- The parameters of the exchange: `e ≤ g/(80 k^2)` for `g = t/2` (line 705). -/
theorem e_le_g (h : FinHyp k t e sigma b D s₀) : e ≤ (t / 2) / (80 * (k : ℝ) ^ 2) := by
  have hk := h.two_le
  have hkp := k_pos hk
  have ht := h.t_pos
  have h1 : e ≤ t * NinvPow k 2 :=
    h.e_le.trans (mul_le_mul_of_nonneg_left (NinvPow_anti hk (by norm_num)) ht.le)
  have h2 := ksq_mul_NinvPow hk (a := 2) (b := 0) rfl
  rw [NinvPow_zero] at h2
  have hk2 : 0 < 80 * (k : ℝ) ^ 2 := by positivity
  rw [le_div_iff₀ hk2]
  have h3 := mul_le_mul_of_nonneg_right h1 hk2.le
  have h4 : t * NinvPow k 2 * (80 * (k : ℝ) ^ 2) = 80 * t * ((k : ℝ) ^ 2 * NinvPow k 2) := by ring
  rw [h4, h2] at h3
  linarith

/-- The total supporting credits of the exchange are below `1/4`:
`k^2 (N^{-500} + 12 N^{-20} + 2/K + 10 e) < 1/4` (lines 709–710). -/
theorem credits_bound_lt (h : FinHyp k t e sigma b D s₀) :
    (k : ℝ) ^ 2 * (NinvPow k 500 + 12 * NinvPow k 20 + 2 / K_scale k + 10 * e) < 1 / 4 := by
  have hk := h.two_le
  have e1 : 2 / K_scale k = 2 * NinvPow k 600 := by rw [div_eq_mul_inv, K_inv]
  have he : e ≤ NinvPow k 16 := by
    have := mul_le_mul_of_nonneg_right h.t_le_one (NinvPow_pos hk 16).le
    linarith [h.e_le]
  have a1 := ksq_mul_NinvPow hk (a := 500) (b := 498) rfl
  have a2 := ksq_mul_NinvPow hk (a := 20) (b := 18) rfl
  have a3 := ksq_mul_NinvPow hk (a := 600) (b := 598) rfl
  have a4 := ksq_mul_NinvPow hk (a := 16) (b := 14) rfl
  have b1 := NinvPow_le_one hk 498
  have b2 := NinvPow_le_one hk 18
  have b3 := NinvPow_le_one hk 598
  have b4 := NinvPow_le_one hk 14
  have hk2 : 0 ≤ (k : ℝ) ^ 2 := by positivity
  have c4 := mul_le_mul_of_nonneg_left he hk2
  rw [e1]
  nlinarith

/-- The threshold `h = u = g/(128 k^3)` with `g = t/2` satisfies `0 < h ≤ 1` (line 711). -/
theorem h_bounds (h : FinHyp k t e sigma b D s₀) :
    0 < (t / 2) / (128 * (k : ℝ) ^ 3) ∧ (t / 2) / (128 * (k : ℝ) ^ 3) ≤ 1 := by
  have hk := h.two_le
  have hkp := k_pos hk
  have ht := h.t_pos
  have h1 := h.t_le_one
  have hk3 : (8 : ℝ) ≤ (k : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) (k_ge_two hk) 3
    norm_num at this
    linarith
  have hd : 0 < 128 * (k : ℝ) ^ 3 := by positivity
  refine ⟨div_pos (by linarith) hd, ?_⟩
  rw [div_le_iff₀ hd]
  linarith

/-- **The exchange** (lines 699–711). Suppose all rows are positive and every crop is taken. Then:
* the last marker values the full bank at `b_{i₀} + k K D_{i₀}`;
* the selected witness has difference `D_{i₀}/(b_{i₀} + k K D_{i₀}) > t/(1 + k K t) > t/2` in the
  last marker's row and zero difference in the reference row, so its difference vector has
  range greater than `g = t/2`;
* `e ≤ g/(80 k^2)`, and every witness difference is at most `1/K` in full bank units;
* the total supporting credits `k^2 (N^{-500} + 12 N^{-20} + 2/K + 10 e)` are below `1/4`;
* the threshold `h = u = g/(128 k^3)` satisfies `0 < h ≤ 1`. -/
theorem exchange_params (h : FinHyp k t e sigma b D s₀) (hA : AnchorSpec k t b D vA i₀)
    (hr : ∀ ℓ i, 0 ≤ vR ℓ i) (hR₀ : ∀ ℓ, vR ℓ i₀ = vA i₀) (hcard : Fintype.card ι = k - 1) :
    vFull b vA vR i₀ = b i₀ + k * K_scale k * D i₀ ∧
      (t / 2 < t / (1 + k * K_scale k * t) ∧
        t / (1 + k * K_scale k * t) < D i₀ / (b i₀ + k * K_scale k * D i₀)) ∧
      (∀ (r : Fin k) (w : Fin k → ℝ), w r = 0 → |w i₀| = D i₀ / vFull b vA vR i₀ →
        ∃ i j, t / 2 < w i - w j) ∧
      e ≤ (t / 2) / (80 * (k : ℝ) ^ 2) ∧
      (∀ i, D i / vFull b vA vR i ≤ 1 / K_scale k) ∧
      (k : ℝ) ^ 2 * (NinvPow k 500 + 12 * NinvPow k 20 + 2 / K_scale k + 10 * e) < 1 / 4 ∧
      (0 < (t / 2) / (128 * (k : ℝ) ^ 3) ∧ (t / 2) / (128 * (k : ℝ) ^ 3) ≤ 1) := by
  refine ⟨vFull_last hA h.two_le hR₀ hcard, witness_ratio h hA,
    fun r w hr0 hw => witness_range h hA hR₀ hcard r w hr0 hw, e_le_g h,
    witness_diff_le h hA hr, credits_bound_lt h, h_bounds h⟩

end AllCrops
end LeanAlmostCubic.Section4.Finance
