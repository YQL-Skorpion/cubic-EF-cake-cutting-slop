import Mathlib

/-!
# Section 4.3: pricing in a common currency

This file formalizes the mathematics of Section 4.3 of `near_cubic.tex` (lines 557–638,
PDF pp. 10–11).

* **Background debits.** At the entry matching each background debit is below `3 F N⁻⁸`,
  since the entry shortfall, the loss of `B`, the slot costs and the leftover add up to at
  most `τ_k + 2 F N⁻¹⁰⁰⁰ + 2 N F N⁻⁵⁰⁰⁰` (`bgDebit_entry_le`, `bgDebit_entry_lt`).
* **Template prefixes and clipping.** `L_s < L_ℓ` fit in any stock parent, a buyer who values
  the short prefix below `L_s/2` gives a measured split, and otherwise every small debit has
  nominal length below `L_s` while a clipped debit has nominal length exactly `L_ℓ`
  (`TemplateView`, `small_target`, `TemplateView.nom_clip_of_le`).
* **Nominal matching and credits.** Any maximum-weight matching of the nominal table uses no
  clipped term, and its least supporting credits are at most `3 k L_s`
  (`maxWeight_nom`, `least_credits_le_sum`, `nom_credits_le`, and `nominal_matching_parked`
  for the debits of the parked background).
* **Cyclic transfers.** The differences `p_j - p̄` are realized by transfers `y_{j-1} - y_j`
  with `min y = 0` and `y_j ≤ k max p` (`transferY`, `cyclic_transfers`).
* **Two lists and a witness.** For a tested edge, the two lists of at most five pieces fit in
  the spare, their reference lengths differ by the nominal supported slack, their values to the
  buyer differ by at most the gap `g_{ij}`, and a positive `v_i(E_{ij}) - g_{ij}` yields a piece
  and its spare mate whose values differ by at least `(v_i(E_{ij}) - g_{ij}) / (8N)`
  (`lists_fit`, `refSum_list_sub_slack`, `valSum_list_sub_le`, `spare_alignment`,
  `alignment_ineq`, `alignment_witness`). `edge_pricing` chains all of this for an open edge of
  a maximum-weight nominal matching with its least credits and cyclic transfers.
* **Witness cap and backup switch.** A discrepancy above `F N⁻⁶⁵⁰` gives a piece far from its
  reference value, otherwise `K D_i` fits in any stock parent, and switching one payment to its
  backup changes every comparison and shortfall by at most `4 D_i`
  (`discCap_split`, `discCap_small`, `backup_switch`, `backup_switch_shortfall`).

Least supporting credits are characterized by minimality (`IsLeastCredits`), and their bound
uses a covering argument: every level below a credit is crossed by a tight arc.

Strict inequalities between literal powers such as `N⁻⁵⁰⁰⁰` make the elaborator unfold
`Monoid.npow`, so this file raises `maxRecDepth`. The proofs themselves work with variable
exponents and only instantiate them at the end.
-/

set_option maxRecDepth 100000

namespace LeanAlmostCubic.Section4.Currency

open Finset MeasureTheory

/-! ## Parameters -/

/-- The number of slots, `N = 1000 k`. -/
def N_slots (k : ℕ) : ℕ := 1000 * k

/-- The slot cap `F = 1 / N`. -/
noncomputable def F_cap (k : ℕ) : ℝ := 1 / (N_slots k : ℝ)

/-- The entry shortfall `τ_k = (1000 k)⁻¹²`. -/
noncomputable def tau (k : ℕ) : ℝ := ((1000 * (k : ℝ)))⁻¹ ^ 12

/-- The reference length `L_s = 20 F N⁻⁸` of the short template prefix. -/
noncomputable def L_short (k : ℕ) : ℝ := 20 * F_cap k * ((N_slots k : ℝ))⁻¹ ^ 8

/-- The reference length `L_ℓ = F N⁻³` of the long template prefix. -/
noncomputable def L_long (k : ℕ) : ℝ := F_cap k * ((N_slots k : ℝ))⁻¹ ^ 3

/-- The bank scale `K = N⁶⁰⁰`. -/
noncomputable def K_scale (k : ℕ) : ℝ := ((N_slots k : ℝ)) ^ 600

/-! ## Numerical facts -/

section Numerics

variable {k : ℕ}

theorem N_slots_cast (k : ℕ) : (N_slots k : ℝ) = 1000 * (k : ℝ) := by
  unfold N_slots; push_cast; ring

theorem two_thousand_le_N (hk : 2 ≤ k) : (2000 : ℝ) ≤ (N_slots k : ℝ) := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [N_slots_cast]; linarith

theorem N_cast_pos (hk : 2 ≤ k) : (0 : ℝ) < (N_slots k : ℝ) := by
  have := two_thousand_le_N hk; linarith

theorem invN_pos (hk : 2 ≤ k) : (0 : ℝ) < (N_slots k : ℝ)⁻¹ := inv_pos.mpr (N_cast_pos hk)

theorem invN_le (hk : 2 ≤ k) : (N_slots k : ℝ)⁻¹ ≤ 1 / 2000 := by
  rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (two_thousand_le_N hk)

theorem F_cap_eq (k : ℕ) : F_cap k = (N_slots k : ℝ)⁻¹ := one_div _

theorem tau_eq (k : ℕ) : tau k = (N_slots k : ℝ)⁻¹ ^ 12 := by rw [tau, N_slots_cast]

theorem N_mul_invN (hk : 2 ≤ k) : (N_slots k : ℝ) * (N_slots k : ℝ)⁻¹ = 1 :=
  mul_inv_cancel₀ (N_cast_pos hk).ne'

theorem k_mul_invN (hk : 2 ≤ k) : (k : ℝ) * (N_slots k : ℝ)⁻¹ = 1 / 1000 := by
  have hk0 : (0 : ℝ) < k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [N_slots_cast]; field_simp

theorem L_short_eq (k : ℕ) : L_short k = 20 * (N_slots k : ℝ)⁻¹ ^ 9 := by
  rw [L_short, F_cap_eq]; ring

theorem L_long_eq (k : ℕ) : L_long k = (N_slots k : ℝ)⁻¹ ^ 4 := by
  rw [L_long, F_cap_eq]; ring

theorem F_cap_pos (hk : 2 ≤ k) : 0 < F_cap k := by rw [F_cap_eq]; exact invN_pos hk

theorem L_short_pos (hk : 2 ≤ k) : 0 < L_short k := by
  rw [L_short_eq]; have := invN_pos hk; positivity

theorem L_long_pos (hk : 2 ≤ k) : 0 < L_long k := by
  rw [L_long_eq]; have := invN_pos hk; positivity

theorem L_long_nonneg (k : ℕ) : 0 ≤ L_long k := by
  rw [L_long_eq]; positivity

/-- Powers of a number in `[0, 1]` decrease with the exponent. -/
theorem pow_anti {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) {m n : ℕ} (h : m ≤ n) : x ^ n ≤ x ^ m :=
  pow_le_pow_of_le_one h0 h1 h

/-- `x · x ^ n ≤ x · x ^ m / 2000` for `m < n` and `0 < x ≤ 1/2000`. -/
theorem mul_pow_le_of_lt {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2000) {m n : ℕ} (h : m < n) :
    x * x ^ n ≤ x * x ^ m / 2000 := by
  have h2 : x ^ n ≤ x ^ (m + 1) := pow_anti h0.le (by linarith) h
  have h3 : x ^ (m + 1) = x ^ m * x := pow_succ x m
  have h4 : 0 ≤ x ^ m := by positivity
  have h5 : x ^ m * x ≤ x ^ m * (1 / 2000) := mul_le_mul_of_nonneg_left h1 h4
  have h6 : x * x ^ n ≤ x * (x ^ m * (1 / 2000)) :=
    mul_le_mul_of_nonneg_left (h2.trans (h3 ▸ h5)) h0.le
  linarith

/-- The entry debit budget, with variable exponents. -/
theorem entry_total_lt_gen (hk : 2 ≤ k) {a b : ℕ} (ha : 10 ≤ a) (hb : 10 ≤ b) :
    tau k + 2 * F_cap k * (N_slots k : ℝ)⁻¹ ^ a
      + 2 * (N_slots k : ℝ) * F_cap k * (N_slots k : ℝ)⁻¹ ^ b
      < 3 * F_cap k * (N_slots k : ℝ)⁻¹ ^ 8 := by
  have hx0 := invN_pos hk
  have hx1 := invN_le hk
  have hNx := N_mul_invN hk
  rw [tau_eq, F_cap_eq]
  generalize (N_slots k : ℝ)⁻¹ = x at hx0 hx1 hNx ⊢
  generalize (N_slots k : ℝ) = N at hNx ⊢
  have hx1' : x ≤ 1 := by linarith
  have h12 : x ^ 12 ≤ x ^ 10 := pow_anti hx0.le hx1' (by norm_num)
  have hA : x ^ a ≤ x ^ 10 := pow_anti hx0.le hx1' ha
  have hB : x ^ b ≤ x ^ 10 := pow_anti hx0.le hx1' hb
  have hxA : x * x ^ a ≤ x ^ a := mul_le_of_le_one_left (by positivity) hx1'
  have hNB : 2 * N * x * x ^ b = 2 * x ^ b := by rw [mul_assoc 2 N x, hNx, mul_one]
  have h8 : 0 < x ^ 8 := by positivity
  have h10 : x ^ 10 = x ^ 2 * x ^ 8 := by ring
  have hsq : 5 * x ^ 2 < 3 * x := by nlinarith
  have h58 := mul_lt_mul_of_pos_right hsq h8
  rw [hNB]
  nlinarith

/-- The entry debit budget: `τ_k + 2 F N⁻¹⁰⁰⁰ + 2 N F N⁻⁵⁰⁰⁰ < 3 F N⁻⁸`. -/
theorem entry_total_lt (hk : 2 ≤ k) :
    tau k + 2 * F_cap k * (N_slots k : ℝ)⁻¹ ^ 1000
      + 2 * (N_slots k : ℝ) * F_cap k * (N_slots k : ℝ)⁻¹ ^ 5000
      < 3 * F_cap k * (N_slots k : ℝ)⁻¹ ^ 8 :=
  entry_total_lt_gen hk (by norm_num) (by norm_num)

/-- `F N⁻ᵃ < 3 F N⁻⁸` for `a ≥ 8`. -/
theorem small_cost_lt_gen (hk : 2 ≤ k) {a : ℕ} (ha : 8 ≤ a) :
    F_cap k * (N_slots k : ℝ)⁻¹ ^ a < 3 * F_cap k * (N_slots k : ℝ)⁻¹ ^ 8 := by
  have hx0 := invN_pos hk
  have hx1 := invN_le hk
  rw [F_cap_eq]
  generalize (N_slots k : ℝ)⁻¹ = x at hx0 hx1 ⊢
  have hA : x ^ a ≤ x ^ 8 := pow_anti hx0.le (by linarith) ha
  have h8 : 0 < x * x ^ 8 := by positivity
  have := mul_le_mul_of_nonneg_left hA hx0.le
  linarith

/-- In the fine case a foreground slot cost is below `3 F N⁻⁸`. -/
theorem fg_cost_lt (hk : 2 ≤ k) :
    F_cap k * (N_slots k : ℝ)⁻¹ ^ 5000 < 3 * F_cap k * (N_slots k : ℝ)⁻¹ ^ 8 :=
  small_cost_lt_gen hk (by norm_num)

/-- `5 L_ℓ + F N⁻ᵃ < F` for `a ≥ 1`. -/
theorem five_L_long_lt_gen (hk : 2 ≤ k) {a : ℕ} (ha : 1 ≤ a) :
    5 * L_long k < F_cap k - F_cap k * (N_slots k : ℝ)⁻¹ ^ a := by
  have hx0 := invN_pos hk
  have hx1 := invN_le hk
  rw [L_long_eq, F_cap_eq]
  generalize (N_slots k : ℝ)⁻¹ = x at hx0 hx1 ⊢
  have h4 : x ^ 4 ≤ x ^ 2 := pow_anti hx0.le (by linarith) (by norm_num)
  have hA : x * x ^ a ≤ x * x ^ 1 :=
    mul_le_mul_of_nonneg_left (pow_anti hx0.le (by linarith) ha) hx0.le
  have h2 : x ^ 2 = x * x := by ring
  have h1 : x * x ^ 1 = x * x := by ring
  have hxx : x * x ≤ x * (1 / 2000) := mul_le_mul_of_nonneg_left hx1 hx0.le
  nlinarith

/-- `L_s < L_ℓ`. -/
theorem L_short_lt_L_long (hk : 2 ≤ k) : L_short k < L_long k := by
  have hx0 := invN_pos hk
  have hx1 := invN_le hk
  rw [L_short_eq, L_long_eq]
  generalize (N_slots k : ℝ)⁻¹ = x at hx0 hx1 ⊢
  have h9 : x ^ 9 = x ^ 5 * x ^ 4 := by ring
  have h5 : x ^ 5 ≤ x ^ 1 := pow_anti hx0.le (by linarith) (by norm_num)
  have h4 : 0 < x ^ 4 := by positivity
  have h20 : 20 * x ^ 5 < 1 := by rw [pow_one] at h5; linarith
  have := mul_lt_mul_of_pos_right h20 h4
  nlinarith

/-- `L_s < L_ℓ < F - F N⁻⁵⁰⁰⁰`: both template prefixes fit strictly inside any stock parent. -/
theorem template_prefixes_fit (hk : 2 ≤ k) :
    L_short k < L_long k ∧ L_long k < F_cap k - F_cap k * (N_slots k : ℝ)⁻¹ ^ 5000 := by
  refine ⟨L_short_lt_L_long hk, ?_⟩
  have h := five_L_long_lt_gen hk (a := 5000) (by norm_num)
  have := L_long_pos hk
  linarith

/-- `L_s / 2 = 10 F N⁻⁸`. -/
theorem half_L_short (k : ℕ) : L_short k / 2 = 10 * F_cap k * (N_slots k : ℝ)⁻¹ ^ 8 := by
  rw [L_short]; ring

/-- `3 k L_s < L_ℓ`. -/
theorem three_k_L_short_lt (hk : 2 ≤ k) : 3 * (k : ℝ) * L_short k < L_long k := by
  have hx0 := invN_pos hk
  have hx1 := invN_le hk
  have hkx := k_mul_invN hk
  rw [L_short_eq, L_long_eq]
  generalize (N_slots k : ℝ)⁻¹ = x at hx0 hx1 hkx ⊢
  have h1 : 3 * (k : ℝ) * (20 * x ^ 9) = 60 * (k * x) * x ^ 8 := by ring
  rw [h1, hkx]
  have h8 : x ^ 8 ≤ x ^ 4 := pow_anti hx0.le (by linarith) (by norm_num)
  have h4 : 0 < x ^ 4 := by positivity
  linarith

/-- `3 k² L_s ≤ L_ℓ`. -/
theorem three_k_sq_L_short_le (hk : 2 ≤ k) : 3 * (k : ℝ) ^ 2 * L_short k ≤ L_long k := by
  have hx0 := invN_pos hk
  have hx1 := invN_le hk
  have hkx := k_mul_invN hk
  rw [L_short_eq, L_long_eq]
  generalize (N_slots k : ℝ)⁻¹ = x at hx0 hx1 hkx ⊢
  have h1 : 3 * (k : ℝ) ^ 2 * (20 * x ^ 9) = 60 * (k * x) ^ 2 * x ^ 7 := by ring
  rw [h1, hkx]
  have h7 : x ^ 7 ≤ x ^ 4 := pow_anti hx0.le (by linarith) (by norm_num)
  have h4 : 0 < x ^ 7 := by positivity
  nlinarith

/-- The larger of the two piece bounds is `L_ℓ`. -/
theorem max_piece_eq (hk : 2 ≤ k) :
    max (L_long k) (3 * (k : ℝ) ^ 2 * L_short k) = L_long k :=
  max_eq_left (three_k_sq_L_short_le hk)

/-- Five pieces of length at most `max L_ℓ (3 k² L_s)` fit strictly inside a parent. -/
theorem five_max_lt (hk : 2 ≤ k) :
    5 * max (L_long k) (3 * (k : ℝ) ^ 2 * L_short k)
      < F_cap k - F_cap k * (N_slots k : ℝ)⁻¹ ^ 5000 := by
  rw [max_piece_eq hk]; exact five_L_long_lt_gen hk (by norm_num)

/-- `3 k² L_s < F - F N⁻⁵⁰⁰⁰`. -/
theorem three_k_sq_L_short_lt (hk : 2 ≤ k) :
    3 * (k : ℝ) ^ 2 * L_short k < F_cap k - F_cap k * (N_slots k : ℝ)⁻¹ ^ 5000 :=
  (three_k_sq_L_short_le hk).trans_lt (template_prefixes_fit hk).2

/-- `F N⁻ᵃ < F N⁻ᵐ / 2` for `m < a`. -/
theorem half_gap_gen (hk : 2 ≤ k) {m a : ℕ} (h : m < a) :
    F_cap k * (N_slots k : ℝ)⁻¹ ^ a < F_cap k * (N_slots k : ℝ)⁻¹ ^ m / 2 := by
  have hx0 := invN_pos hk
  have hx1 := invN_le hk
  rw [F_cap_eq]
  generalize (N_slots k : ℝ)⁻¹ = x at hx0 hx1 ⊢
  have := mul_pow_le_of_lt hx0 hx1 h
  have : 0 < x * x ^ m := by positivity
  linarith

/-- `F N⁻ᵐ + F N⁻ᵃ < F` for `1 ≤ m` and `1 ≤ a`. -/
theorem two_small_lt_F_gen (hk : 2 ≤ k) {m a : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a) :
    F_cap k * (N_slots k : ℝ)⁻¹ ^ m < F_cap k - F_cap k * (N_slots k : ℝ)⁻¹ ^ a := by
  have hx0 := invN_pos hk
  have hx1 := invN_le hk
  rw [F_cap_eq]
  generalize (N_slots k : ℝ)⁻¹ = x at hx0 hx1 ⊢
  have h1 := mul_pow_le_of_lt hx0 hx1 (show 0 < m by omega)
  have h2 := mul_pow_le_of_lt hx0 hx1 (show 0 < a by omega)
  simp only [pow_zero, mul_one] at h1 h2
  linarith

/-- `N⁶⁰⁰ · N⁻⁽⁶⁰⁰⁺ᵐ⁾ = N⁻ᵐ`, with variable exponents. -/
theorem K_scale_mul_gen (hk : 2 ≤ k) {m n : ℕ} (h : n = 600 + m) :
    K_scale k * (N_slots k : ℝ)⁻¹ ^ n = (N_slots k : ℝ)⁻¹ ^ m := by
  rw [h, pow_add, ← mul_assoc, K_scale, ← mul_pow, N_mul_invN hk, one_pow, one_mul]

/-- `10 ≤ 8 N`. -/
theorem ten_le_eight_N (hk : 2 ≤ k) : (10 : ℝ) ≤ 8 * (N_slots k : ℝ) := by
  have := two_thousand_le_N hk; linarith

end Numerics

/-! ## Maxima over open labels -/

section OpenMax

variable {k : ℕ}

/-- The largest value of `f` over the labels `ℓ` with `O ℓ` (zero if there are none). -/
noncomputable def openMax (O : Fin k → Prop) (f : Fin k → ℝ) : ℝ :=
  ⨆ ℓ : {ℓ : Fin k // O ℓ}, f ℓ

theorem le_openMax {O : Fin k → Prop} {f : Fin k → ℝ} {ℓ : Fin k} (h : O ℓ) :
    f ℓ ≤ openMax O f :=
  le_ciSup (f := fun ℓ : {ℓ : Fin k // O ℓ} => f ℓ) (Set.finite_range _).bddAbove ⟨ℓ, h⟩

theorem openMax_le {O : Fin k → Prop} {f : Fin k → ℝ} {c : ℝ} (hne : ∃ ℓ, O ℓ)
    (h : ∀ ℓ, O ℓ → f ℓ ≤ c) : openMax O f ≤ c := by
  obtain ⟨ℓ₀, h₀⟩ := hne
  have : Nonempty {ℓ : Fin k // O ℓ} := ⟨⟨ℓ₀, h₀⟩⟩
  exact ciSup_le fun ℓ => h ℓ.1 ℓ.2

theorem openMax_le_add {O : Fin k → Prop} {f g : Fin k → ℝ} {δ : ℝ} (hne : ∃ ℓ, O ℓ)
    (h : ∀ ℓ, O ℓ → f ℓ ≤ g ℓ + δ) : openMax O f ≤ openMax O g + δ :=
  openMax_le hne fun ℓ hℓ => (h ℓ hℓ).trans (by linarith [le_openMax (f := g) hℓ])

/-- The debit of label `j` in a row: the largest open value minus the value of `j`. -/
noncomputable def debit (O : Fin k → Prop) (f : Fin k → ℝ) (j : Fin k) : ℝ :=
  openMax O f - f j

theorem debit_nonneg {O : Fin k → Prop} {f : Fin k → ℝ} {j : Fin k} (h : O j) :
    0 ≤ debit O f j := by
  unfold debit; linarith [le_openMax (f := f) h]

end OpenMax

/-! ## Background debits (lines 566–574) -/

section BackgroundDebits

variable {k : ℕ}

/-- The value in row `i` of the background parked on label `ℓ`. The label holds the slots
`slots ℓ`, each worth `F - c i s`. The label `ℓB` holding `W₀ \ B` loses `b i`, and the fixed
label `ℓfix` also holds the leftover, worth `∑ s, c i s`. -/
noncomputable def parkVal (c : Fin k → Fin (N_slots k) → ℝ)
    (slots : Fin k → Finset (Fin (N_slots k))) (b : Fin k → ℝ) (ℓB ℓfix : Fin k)
    (i ℓ : Fin k) : ℝ :=
  (∑ s ∈ slots ℓ, (F_cap k - c i s)) - (if ℓ = ℓB then b i else 0)
    + (if ℓ = ℓfix then ∑ s, c i s else 0)

/-- The fixed background value of label `ℓ` in row `i`: its value before the stage plus the
parked background. -/
noncomputable def bgVal (pre : Fin k → Fin k → ℝ) (c : Fin k → Fin (N_slots k) → ℝ)
    (slots : Fin k → Finset (Fin (N_slots k))) (b : Fin k → ℝ) (ℓB ℓfix : Fin k)
    (i ℓ : Fin k) : ℝ :=
  pre i ℓ + parkVal c slots b ℓB ℓfix i ℓ

/-- The background debit of label `j` in row `i`: the maximum over open labels of the fixed
values minus the fixed value of `j`. -/
noncomputable def bgDebit (G : Fin k → Fin k → Prop) (pre : Fin k → Fin k → ℝ)
    (c : Fin k → Fin (N_slots k) → ℝ) (slots : Fin k → Finset (Fin (N_slots k)))
    (b : Fin k → ℝ) (ℓB ℓfix : Fin k) (i j : Fin k) : ℝ :=
  debit (G i) (bgVal pre c slots b ℓB ℓfix i) j

theorem bgDebit_nonneg {G : Fin k → Fin k → Prop} {pre c slots b ℓB ℓfix} {i j : Fin k}
    (h : G i j) : 0 ≤ bgDebit G pre c slots b ℓB ℓfix i j :=
  debit_nonneg h

/-- Two labels with the same number of slots differ in parked value by at most the slot costs
of one label, the loss of `B` and the leftover. -/
theorem parkVal_sub_le {c : Fin k → Fin (N_slots k) → ℝ}
    {slots : Fin k → Finset (Fin (N_slots k))} {b : Fin k → ℝ} {ℓB ℓfix : Fin k} {cnt : ℕ}
    (hcard : ∀ ℓ, (slots ℓ).card = cnt) {y z : ℝ}
    (hc : ∀ i s, 0 ≤ c i s ∧ c i s ≤ F_cap k * y) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 2 * F_cap k * z)
    (i ℓ j : Fin k) :
    parkVal c slots b ℓB ℓfix i ℓ - parkVal c slots b ℓB ℓfix i j
      ≤ 2 * F_cap k * z + 2 * (N_slots k : ℝ) * F_cap k * y := by
  have hNpos : 0 < N_slots k := by unfold N_slots; have := i.pos; omega
  have hεc : 0 ≤ F_cap k * y := (hc i ⟨0, hNpos⟩).1.trans (hc i _).2
  have hsum : ∀ ℓ', ∑ s ∈ slots ℓ', (F_cap k - c i s)
      = (cnt : ℝ) * F_cap k - ∑ s ∈ slots ℓ', c i s := by
    intro ℓ'
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
  have hN : ∀ ℓ', ((slots ℓ').card : ℝ) ≤ (N_slots k : ℝ) := fun ℓ' => by
    have := Finset.card_le_univ (slots ℓ')
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hsc : ∀ ℓ', ∑ s ∈ slots ℓ', c i s ≤ (N_slots k : ℝ) * (F_cap k * y) := fun ℓ' => by
    have h1 := Finset.sum_le_card_nsmul (slots ℓ') (c i) (F_cap k * y) (fun s _ => (hc i s).2)
    rw [nsmul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hN ℓ') hεc)
  have hsc0 : ∀ ℓ', 0 ≤ ∑ s ∈ slots ℓ', c i s := fun ℓ' =>
    Finset.sum_nonneg fun s _ => (hc i s).1
  have hlo : ∑ s, c i s ≤ (N_slots k : ℝ) * (F_cap k * y) := by
    have h1 := Finset.sum_le_card_nsmul (univ : Finset (Fin (N_slots k))) (c i) (F_cap k * y)
      (fun s _ => (hc i s).2)
    rwa [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at h1
  have hlo0 : 0 ≤ ∑ s, c i s := Finset.sum_nonneg fun s _ => (hc i s).1
  have hb0 := hb i
  have hj := hsc j
  have hl := hsc0 ℓ
  have hassoc : (N_slots k : ℝ) * (F_cap k * y) = (N_slots k : ℝ) * F_cap k * y := by ring
  unfold parkVal
  rw [hsum ℓ, hsum j]
  split_ifs <;> linarith

/-- At the entry matching, each background debit is at most the entry shortfall plus the
variation of the parked background. -/
theorem bgDebit_entry_le_gen {G : Fin k → Fin k → Prop} {pre : Fin k → Fin k → ℝ}
    {c : Fin k → Fin (N_slots k) → ℝ} {slots : Fin k → Finset (Fin (N_slots k))}
    {b : Fin k → ℝ} {ℓB ℓfix : Fin k} {cnt : ℕ} (hcard : ∀ ℓ, (slots ℓ).card = cnt) {y z : ℝ}
    (hc : ∀ i s, 0 ≤ c i s ∧ c i s ≤ F_cap k * y) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 2 * F_cap k * z)
    {Me : Fin k → Fin k} (hMe : ∀ i, G i (Me i))
    (hentry : ∀ i, openMax (G i) (pre i) - pre i (Me i) ≤ tau k) (i : Fin k) :
    bgDebit G pre c slots b ℓB ℓfix i (Me i)
      ≤ tau k + 2 * F_cap k * z + 2 * (N_slots k : ℝ) * F_cap k * y := by
  unfold bgDebit debit
  have hmax : openMax (G i) (bgVal pre c slots b ℓB ℓfix i)
      ≤ bgVal pre c slots b ℓB ℓfix i (Me i)
        + (tau k + 2 * F_cap k * z + 2 * (N_slots k : ℝ) * F_cap k * y) :=
    openMax_le ⟨Me i, hMe i⟩ fun ℓ hℓ => by
      have h1 := le_openMax (f := pre i) hℓ
      have h2 := parkVal_sub_le (ℓB := ℓB) (ℓfix := ℓfix) hcard hc hb i ℓ (Me i)
      have h3 := hentry i
      unfold bgVal; linarith
  linarith

/-- **Entry background debits** (line 574). Every label holds the same number of parked slots,
each slot cost is in `[0, F N⁻⁵⁰⁰⁰]`, and `b_i ∈ [0, 2 F N⁻¹⁰⁰⁰]`. If the entry shortfall is at
most `τ_k`, then each background debit at the entry matching is at most
`τ_k + 2 F N⁻¹⁰⁰⁰ + 2 N F N⁻⁵⁰⁰⁰`. -/
theorem bgDebit_entry_le {G : Fin k → Fin k → Prop} {pre : Fin k → Fin k → ℝ}
    {c : Fin k → Fin (N_slots k) → ℝ} {slots : Fin k → Finset (Fin (N_slots k))}
    {b : Fin k → ℝ} {ℓB ℓfix : Fin k} {cnt : ℕ} (hcard : ∀ ℓ, (slots ℓ).card = cnt)
    (hc : ∀ i s, 0 ≤ c i s ∧ c i s ≤ F_cap k * (N_slots k : ℝ)⁻¹ ^ 5000)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 2 * F_cap k * (N_slots k : ℝ)⁻¹ ^ 1000)
    {Me : Fin k → Fin k} (hMe : ∀ i, G i (Me i))
    (hentry : ∀ i, openMax (G i) (pre i) - pre i (Me i) ≤ tau k) (i : Fin k) :
    bgDebit G pre c slots b ℓB ℓfix i (Me i)
      ≤ tau k + 2 * F_cap k * (N_slots k : ℝ)⁻¹ ^ 1000
        + 2 * (N_slots k : ℝ) * F_cap k * (N_slots k : ℝ)⁻¹ ^ 5000 :=
  bgDebit_entry_le_gen hcard hc hb hMe hentry i

/-- **Entry background debits are below `3 F N⁻⁸`** (line 572). -/
theorem bgDebit_entry_lt (hk : 2 ≤ k) {G : Fin k → Fin k → Prop} {pre : Fin k → Fin k → ℝ}
    {c : Fin k → Fin (N_slots k) → ℝ} {slots : Fin k → Finset (Fin (N_slots k))}
    {b : Fin k → ℝ} {ℓB ℓfix : Fin k} {cnt : ℕ} (hcard : ∀ ℓ, (slots ℓ).card = cnt)
    (hc : ∀ i s, 0 ≤ c i s ∧ c i s ≤ F_cap k * (N_slots k : ℝ)⁻¹ ^ 5000)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 2 * F_cap k * (N_slots k : ℝ)⁻¹ ^ 1000)
    {Me : Fin k → Fin k} (hMe : ∀ i, G i (Me i))
    (hentry : ∀ i, openMax (G i) (pre i) - pre i (Me i) ≤ tau k) (i : Fin k) :
    bgDebit G pre c slots b ℓB ℓfix i (Me i) < 3 * F_cap k * (N_slots k : ℝ)⁻¹ ^ 8 :=
  (bgDebit_entry_le hcard hc hb hMe hentry i).trans_lt (entry_total_lt hk)

end BackgroundDebits

/-! ## Template prefixes and clipping (lines 559–584) -/

/-- One buyer's view of the template parent. `tv ℓ` is her value of the template prefix of
reference length `ℓ`, and `cut x` is the reference length of the recorded prefix worth `x` to
her, for targets up to her value of the long prefix. -/
structure TemplateView (k : ℕ) where
  /-- The buyer's value of the template prefix of reference length `ℓ`. -/
  tv : ℝ → ℝ
  /-- The reference length of the recorded template prefix worth `x` to the buyer. -/
  cut : ℝ → ℝ
  tv_mono : Monotone tv
  cut_spec : ∀ x, 0 ≤ x → x ≤ tv (L_long k) → tv (cut x) = x
  cut_nonneg : ∀ x, 0 ≤ x → 0 ≤ cut x

namespace TemplateView

variable {k : ℕ} (T : TemplateView k)

/-- The clipping rule: a debit is clipped to the buyer's value of the long prefix. -/
noncomputable def clip (x : ℝ) : ℝ := min x (T.tv (L_long k))

/-- The nominal length `t_i(x)` of a debit after clipping: the endpoint of the long prefix at
and above its row value, and the recorded cut otherwise. -/
noncomputable def nom (x : ℝ) : ℝ := if T.tv (L_long k) ≤ x then L_long k else T.cut x

variable {T}

/-- A target below the value of a prefix is cut strictly inside that prefix. -/
theorem cut_lt_of_lt {x ℓ : ℝ} (hx : 0 ≤ x) (hxl : x ≤ T.tv (L_long k)) (h : x < T.tv ℓ) :
    T.cut x < ℓ := by
  by_contra hc
  have h1 := T.tv_mono (not_lt.mp hc)
  rw [T.cut_spec x hx hxl] at h1
  linarith

/-- The recorded cuts are nondecreasing in the target. -/
theorem cut_mono {x x' : ℝ} (hx : 0 ≤ x) (hxx' : x ≤ x') (hx' : x' ≤ T.tv (L_long k)) :
    T.cut x ≤ T.cut x' := by
  rcases hxx'.lt_or_eq with h | h
  · refine (cut_lt_of_lt hx (hxx'.trans hx') ?_).le
    rw [T.cut_spec x' (hx.trans hxx') hx']; exact h
  · rw [h]

/-- An unclipped target is cut strictly inside the long prefix. -/
theorem cut_lt_long {x : ℝ} (hx : 0 ≤ x) (h : x < T.tv (L_long k)) : T.cut x < L_long k :=
  cut_lt_of_lt hx h.le h

theorem clip_le (x : ℝ) : T.clip x ≤ x := min_le_left _ _

theorem clip_of_le {x : ℝ} (h : x ≤ T.tv (L_long k)) : T.clip x = x := min_eq_left h

theorem nom_of_le {x : ℝ} (h : T.tv (L_long k) ≤ x) : T.nom x = L_long k := by
  unfold nom; simp only [h, ↓reduceIte]

theorem nom_of_lt {x : ℝ} (h : x < T.tv (L_long k)) : T.nom x = T.cut x := by
  have h' : ¬ T.tv (L_long k) ≤ x := not_le.mpr h
  unfold nom; simp only [h', ↓reduceIte]

theorem nom_le_long {x : ℝ} (hx : 0 ≤ x) : T.nom x ≤ L_long k := by
  rcases le_or_gt (T.tv (L_long k)) x with h | h
  · rw [nom_of_le h]
  · rw [nom_of_lt h]; exact (cut_lt_long hx h).le

theorem nom_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ T.nom x := by
  rcases le_or_gt (T.tv (L_long k)) x with h | h
  · rw [nom_of_le h]; exact L_long_nonneg k
  · rw [nom_of_lt h]; exact T.cut_nonneg x hx

/-- The template prefix of nominal length `t_i(x)` is worth the clipped debit to the buyer. -/
theorem tv_nom {x : ℝ} (hx : 0 ≤ x) : T.tv (T.nom x) = T.clip x := by
  rcases le_or_gt (T.tv (L_long k)) x with h | h
  · rw [nom_of_le h, clip, min_eq_right h]
  · rw [nom_of_lt h, T.cut_spec x hx h.le, clip_of_le h.le]

/-- Clipping does not change the nominal length. -/
theorem nom_clip (x : ℝ) : T.nom (T.clip x) = T.nom x := by
  rcases le_or_gt (T.tv (L_long k)) x with h | h
  · rw [clip, min_eq_right h, nom_of_le le_rfl, nom_of_le h]
  · rw [clip_of_le h.le]

/-- **A clipped debit has nominal length exactly `L_ℓ`** (line 579). -/
theorem nom_clip_of_le {x : ℝ} (h : T.tv (L_long k) ≤ x) : T.nom (T.clip x) = L_long k := by
  rw [clip, min_eq_right h, nom_of_le le_rfl]

end TemplateView

section Template

variable {k : ℕ}

/-- **The short-prefix test** (line 577). If the reference buyer values the short prefix at
`L_s` and buyer `i` values it below `L_s / 2`, the two values differ by more than
`L_s / 2 = 10 F N⁻⁸`, which exceeds the measured-split threshold `F N⁻⁵⁰⁰⁰`. -/
theorem short_prefix_split (hk : 2 ≤ k) {vr vi : ℝ} (hr : vr = L_short k)
    (hi : vi < L_short k / 2) :
    L_short k / 2 < vr - vi ∧ L_short k / 2 = 10 * F_cap k * (N_slots k : ℝ)⁻¹ ^ 8 ∧
      F_cap k * (N_slots k : ℝ)⁻¹ ^ 5000 < L_short k / 2 := by
  refine ⟨by rw [hr]; linarith, half_L_short k, ?_⟩
  rw [half_L_short]
  have h1 := small_cost_lt_gen hk (a := 5000) (by norm_num)
  have h2 : 0 < F_cap k * (N_slots k : ℝ)⁻¹ ^ 8 := by
    have := F_cap_pos hk; have := invN_pos hk; positivity
  linarith

/-- **Small targets** (line 578). If buyer `i` values the short prefix at least `L_s / 2`, then
every target in `[0, 3 F N⁻⁸)` is unclipped and has nominal length below `L_s`. -/
theorem small_target (hk : 2 ≤ k) {T : TemplateView k}
    (hshort : L_short k / 2 ≤ T.tv (L_short k)) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x < 3 * F_cap k * (N_slots k : ℝ)⁻¹ ^ 8) :
    x < T.tv (L_long k) ∧ T.clip x = x ∧ T.nom x = T.cut x ∧ T.nom x < L_short k := by
  have h8 : 0 < F_cap k * (N_slots k : ℝ)⁻¹ ^ 8 := by
    have := F_cap_pos hk; have := invN_pos hk; positivity
  have hxs : x < T.tv (L_short k) := by
    have := half_L_short k; linarith
  have hsl : T.tv (L_short k) ≤ T.tv (L_long k) := T.tv_mono (L_short_lt_L_long hk).le
  have hxl : x < T.tv (L_long k) := hxs.trans_le hsl
  refine ⟨hxl, TemplateView.clip_of_le hxl.le, TemplateView.nom_of_lt hxl, ?_⟩
  rw [TemplateView.nom_of_lt hxl]
  exact TemplateView.cut_lt_of_lt hx0 hxl.le hxs

/-- **Unclipped targets fit** (line 580). A target below the buyer's value of the long prefix
is cut strictly inside the long prefix, hence strictly inside the template parent. -/
theorem unclipped_target_fits (hk : 2 ≤ k) {T : TemplateView k} {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x < T.tv (L_long k)) :
    T.cut x < L_long k ∧ L_long k < F_cap k - F_cap k * (N_slots k : ℝ)⁻¹ ^ 5000 :=
  ⟨TemplateView.cut_lt_long hx0 hx, (template_prefixes_fit hk).2⟩

end Template

/-! ## The nominal table and its matchings (lines 585–588) -/

section NominalTable

variable {k : ℕ}

/-- The nominal cost of label `ℓ` in one row: the nominal lengths of its background debit and
of its foreground terms. -/
noncomputable def nomCostRow (T : TemplateView k) (bg : Fin k → ℝ) (fg : Fin k → List ℝ)
    (ℓ : Fin k) : ℝ :=
  T.nom (bg ℓ) + ((fg ℓ).map T.nom).sum

/-- The nominal cost of label `ℓ` in row `i`. -/
noncomputable def nomCost (Tm : Fin k → TemplateView k) (bg : Fin k → Fin k → ℝ)
    (fg : Fin k → Fin k → List ℝ) (i ℓ : Fin k) : ℝ :=
  nomCostRow (Tm i) (bg i) (fg i) ℓ

/-- The nominal table `T_nom i ℓ`, the negative sum of the nominal lengths of the terms. -/
noncomputable def nomTable (Tm : Fin k → TemplateView k) (bg : Fin k → Fin k → ℝ)
    (fg : Fin k → Fin k → List ℝ) (i ℓ : Fin k) : ℝ :=
  -nomCost Tm bg fg i ℓ

/-- A perfect matching on open edges. -/
def IsOpenMatching (G : Fin k → Fin k → Prop) (M : Equiv.Perm (Fin k)) : Prop :=
  ∀ i, G i (M i)

/-- A maximum-weight matching of the table `T` on the open graph `G`. -/
def IsMaxWeight (G : Fin k → Fin k → Prop) (T : Fin k → Fin k → ℝ)
    (M : Equiv.Perm (Fin k)) : Prop :=
  IsOpenMatching G M ∧
    ∀ M' : Equiv.Perm (Fin k), IsOpenMatching G M' → ∑ i, T i (M' i) ≤ ∑ i, T i (M i)

theorem nomCostRow_nonneg {T : TemplateView k} {bg : Fin k → ℝ} {fg : Fin k → List ℝ}
    {ℓ : Fin k} (hbg0 : 0 ≤ bg ℓ) (hfg0 : ∀ c ∈ fg ℓ, 0 ≤ c) : 0 ≤ nomCostRow T bg fg ℓ := by
  unfold nomCostRow
  have h1 := TemplateView.nom_nonneg (T := T) hbg0
  have h2 : 0 ≤ ((fg ℓ).map T.nom).sum := List.sum_nonneg fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact TemplateView.nom_nonneg (hfg0 c hc)
  linarith

theorem fg_nom_sum_le {T : TemplateView k} {l : List ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hlen : l.length ≤ 2) (h : ∀ c ∈ l, T.nom c ≤ B) : (l.map T.nom).sum ≤ 2 * B := by
  have h1 := List.sum_le_length_nsmul (l.map T.nom) B fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact h c hc
  rw [List.length_map, nsmul_eq_mul] at h1
  have h2 : (l.length : ℝ) ≤ 2 := by exact_mod_cast hlen
  nlinarith

/-- At the entry matching, a buyer's nominal cost is at most `3 L_s`. -/
theorem nomCostRow_small (hk : 2 ≤ k) {T : TemplateView k}
    (hshort : L_short k / 2 ≤ T.tv (L_short k)) {bg : Fin k → ℝ} {fg : Fin k → List ℝ}
    {ℓ : Fin k} (hbg0 : 0 ≤ bg ℓ) (hbg : bg ℓ < 3 * F_cap k * (N_slots k : ℝ)⁻¹ ^ 8)
    (hlen : (fg ℓ).length ≤ 2)
    (hfg : ∀ c ∈ fg ℓ, 0 ≤ c ∧ c < 3 * F_cap k * (N_slots k : ℝ)⁻¹ ^ 8) :
    nomCostRow T bg fg ℓ ≤ 3 * L_short k := by
  unfold nomCostRow
  have h1 := (small_target hk hshort hbg0 hbg).2.2.2
  have h2 := fg_nom_sum_le (T := T) (L_short_pos hk).le hlen fun c hc =>
    (small_target hk hshort (hfg c hc).1 (hfg c hc).2).2.2.2.le
  linarith

/-- **The nominal matching uses no clipped term** (lines 585–587). Suppose every buyer values
the short prefix at least `L_s / 2`, all debits are nonnegative, each label carries at most two
foreground terms of cost at most `F N⁻⁵⁰⁰⁰`, and the background debits at the entry matching
are below `3 F N⁻⁸`. Then the entry matching costs at most `3 k L_s < L_ℓ`, and any
maximum-weight matching `M` of the nominal table has `nomCost i (M i) ≤ 3 k L_s` and an
unclipped background debit in every row. -/
theorem maxWeight_nom (hk : 2 ≤ k) {G : Fin k → Fin k → Prop} {Tm : Fin k → TemplateView k}
    {bg : Fin k → Fin k → ℝ} {fg : Fin k → Fin k → List ℝ}
    (hshort : ∀ i, L_short k / 2 ≤ (Tm i).tv (L_short k)) (hbg0 : ∀ i ℓ, G i ℓ → 0 ≤ bg i ℓ)
    (hfg : ∀ i ℓ, (fg i ℓ).length ≤ 2 ∧
      ∀ c ∈ fg i ℓ, 0 ≤ c ∧ c ≤ F_cap k * (N_slots k : ℝ)⁻¹ ^ 5000)
    {Me : Equiv.Perm (Fin k)} (hMe : IsOpenMatching G Me)
    (hentry : ∀ i, bg i (Me i) < 3 * F_cap k * (N_slots k : ℝ)⁻¹ ^ 8)
    {M : Equiv.Perm (Fin k)} (hM : IsMaxWeight G (nomTable Tm bg fg) M) :
    (∀ i, nomCost Tm bg fg i (Me i) ≤ 3 * L_short k) ∧
    ∑ i, nomCost Tm bg fg i (Me i) ≤ 3 * (k : ℝ) * L_short k ∧
    3 * (k : ℝ) * L_short k < L_long k ∧
    ∀ i, nomCost Tm bg fg i (M i) ≤ 3 * (k : ℝ) * L_short k ∧
      bg i (M i) < (Tm i).tv (L_long k) ∧ (Tm i).clip (bg i (M i)) = bg i (M i) := by
  have hfg' : ∀ i ℓ, ∀ c ∈ fg i ℓ, 0 ≤ c ∧ c < 3 * F_cap k * (N_slots k : ℝ)⁻¹ ^ 8 :=
    fun i ℓ c hc => ⟨((hfg i ℓ).2 c hc).1, ((hfg i ℓ).2 c hc).2.trans_lt (fg_cost_lt hk)⟩
  have hE : ∀ i, nomCost Tm bg fg i (Me i) ≤ 3 * L_short k := fun i =>
    nomCostRow_small hk (hshort i) (hbg0 i (Me i) (hMe i)) (hentry i) (hfg i (Me i)).1
      (hfg' i (Me i))
  have hsumE : ∑ i, nomCost Tm bg fg i (Me i) ≤ 3 * (k : ℝ) * L_short k := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ univ) => hE i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith
  have hnn : ∀ i ℓ, G i ℓ → 0 ≤ nomCost Tm bg fg i ℓ := fun i ℓ hℓ =>
    nomCostRow_nonneg (hbg0 i ℓ hℓ) fun c hc => ((hfg i ℓ).2 c hc).1
  have hsumM : ∑ i, nomCost Tm bg fg i (M i) ≤ ∑ i, nomCost Tm bg fg i (Me i) := by
    have h1 := hM.2 Me hMe
    simp only [nomTable, Finset.sum_neg_distrib] at h1
    linarith
  have hlt := three_k_L_short_lt hk
  refine ⟨hE, hsumE, hlt, fun i => ?_⟩
  have hi : nomCost Tm bg fg i (M i) ≤ 3 * (k : ℝ) * L_short k :=
    ((Finset.single_le_sum (fun j _ => hnn j (M j) (hM.1 j)) (mem_univ i)).trans hsumM).trans hsumE
  have hunc : bg i (M i) < (Tm i).tv (L_long k) := by
    by_contra hc
    have h1 := TemplateView.nom_of_le (not_lt.mp hc)
    have h2 : 0 ≤ ((fg i (M i)).map (Tm i).nom).sum := List.sum_nonneg fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact TemplateView.nom_nonneg ((hfg i (M i)).2 c hc).1
    have h3 : nomCost Tm bg fg i (M i) = (Tm i).nom (bg i (M i))
        + ((fg i (M i)).map (Tm i).nom).sum := rfl
    linarith
  exact ⟨hi, hunc, TemplateView.clip_of_le hunc.le⟩

end NominalTable

/-! ## Least supporting credits (lines 586–588) -/

section Credits

variable {k : ℕ}

/-- The credits `p` support the matching `M` of the table `T` on the open graph `G`. -/
def Supports (G : Fin k → Fin k → Prop) (T : Fin k → Fin k → ℝ) (M : Equiv.Perm (Fin k))
    (p : Fin k → ℝ) : Prop :=
  ∀ i j, G i j → T i j + p j ≤ T i (M i) + p (M i)

/-- `p` are the least nonnegative supporting credits: they are nonnegative, support `M`, and
lie below every other nonnegative supporting credit vector. -/
def IsLeastCredits (G : Fin k → Fin k → Prop) (T : Fin k → Fin k → ℝ)
    (M : Equiv.Perm (Fin k)) (p : Fin k → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ Supports G T M p ∧
    ∀ q : Fin k → ℝ, (∀ j, 0 ≤ q j) → Supports G T M q → ∀ j, p j ≤ q j

/-- The supported slack `s_T(i, j)` of the table `T` at the matching `M` with credits `p`. -/
def supportedSlack (T : Fin k → Fin k → ℝ) (M : Equiv.Perm (Fin k)) (p : Fin k → ℝ)
    (i j : Fin k) : ℝ :=
  T i (M i) + p (M i) - p j - T i j

theorem supportedSlack_nonneg {G : Fin k → Fin k → Prop} {T : Fin k → Fin k → ℝ}
    {M : Equiv.Perm (Fin k)} {p : Fin k → ℝ} (hp : Supports G T M p) {i j : Fin k}
    (hij : G i j) : 0 ≤ supportedSlack T M p i j := by
  have := hp i j hij; unfold supportedSlack; linarith

/-- For least credits, every level `θ` below a credit is crossed by a tight arc: some label `u`
has `p u - c (M⁻¹ u) ≤ θ < p u`. -/
theorem least_credits_cover {G : Fin k → Fin k → Prop} {T : Fin k → Fin k → ℝ}
    {M : Equiv.Perm (Fin k)} {p : Fin k → ℝ} (hp : IsLeastCredits G T M p) {c : Fin k → ℝ}
    (hc0 : ∀ i, 0 ≤ c i) (harc : ∀ i j, G i j → T i j - T i (M i) ≤ c i) {θ : ℝ}
    (hθ : 0 ≤ θ) {a : Fin k} (ha : θ < p a) :
    ∃ u, p u - c (M.symm u) ≤ θ ∧ θ < p u := by
  classical
  by_contra hcon
  have hcon' : ∀ u, θ < p u → θ < p u - c (M.symm u) := fun u hu => by
    by_contra h
    exact hcon ⟨u, not_lt.mp h, hu⟩
  set U := univ.filter (fun u => θ < p u) with hU
  have hUne : U.Nonempty := ⟨a, by simp [hU, ha]⟩
  set ε := U.inf' hUne (fun u => p u - c (M.symm u) - θ) with hε
  have hεpos : 0 < ε := (Finset.lt_inf'_iff hUne).2 fun u hu => by
    have hu' : θ < p u := (Finset.mem_filter.1 hu).2
    have := hcon' u hu'
    linarith
  have hεle : ∀ u, θ < p u → ε ≤ p u - c (M.symm u) - θ := fun u hu =>
    Finset.inf'_le _ (by simp [hU, hu])
  set q : Fin k → ℝ := fun u => if θ < p u then p u - ε else p u with hq
  have hq0 : ∀ u, 0 ≤ q u := fun u => by
    simp only [hq]
    split_ifs with h
    · have := hεle u h; have := hc0 (M.symm u); linarith
    · exact hp.1 u
  have hqS : Supports G T M q := by
    intro i j hij
    have hs := hp.2.1 i j hij
    have harc' := harc i j hij
    have hle := hεle (M i)
    rw [Equiv.symm_apply_apply] at hle
    simp only [hq]
    split_ifs
    all_goals first | linarith | linarith [hle ‹θ < p (M i)›]
  have := hp.2.2 q hq0 hqS a
  simp only [hq, ha, ↓reduceIte] at this
  linarith

/-- **Least credits are bounded by the sum of the arc bounds** (Section 1, line 74). If every
arc out of `M(i)` has length `T i j - T i (M i) ≤ c i` with `c ≥ 0`, then every least
nonnegative supporting credit is at most `∑ i, c i`. -/
theorem least_credits_le_sum {G : Fin k → Fin k → Prop} {T : Fin k → Fin k → ℝ}
    {M : Equiv.Perm (Fin k)} {p : Fin k → ℝ} (hp : IsLeastCredits G T M p) {c : Fin k → ℝ}
    (hc0 : ∀ i, 0 ≤ c i) (harc : ∀ i j, G i j → T i j - T i (M i) ≤ c i) (a : Fin k) :
    p a ≤ ∑ i, c i := by
  have hcover : Set.Ico 0 (p a) ⊆ ⋃ u, Set.Ico (p u - c (M.symm u)) (p u) := by
    intro θ hθ
    obtain ⟨u, hu1, hu2⟩ := least_credits_cover hp hc0 harc hθ.1 hθ.2
    exact Set.mem_iUnion.2 ⟨u, hu1, hu2⟩
  have h1 := (measure_mono (μ := volume) hcover).trans (measure_iUnion_fintype_le volume _)
  simp only [Real.volume_Ico, sub_zero, sub_sub_cancel] at h1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => hc0 _),
    ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun u _ => hc0 _)] at h1
  rwa [Equiv.sum_comp M.symm c] at h1

end Credits

section NominalCredits

variable {k : ℕ}

/-- **Each nominal shortfall at `M` is at most its assigned cost** (line 587). -/
theorem nom_shortfall_le {G : Fin k → Fin k → Prop} {Tm : Fin k → TemplateView k}
    {bg : Fin k → Fin k → ℝ} {fg : Fin k → Fin k → List ℝ} (hbg0 : ∀ i ℓ, G i ℓ → 0 ≤ bg i ℓ)
    (hfg0 : ∀ i ℓ, ∀ c ∈ fg i ℓ, 0 ≤ c) {M : Equiv.Perm (Fin k)} (hM : IsOpenMatching G M)
    (i : Fin k) :
    openMax (G i) (nomTable Tm bg fg i) - nomTable Tm bg fg i (M i)
      ≤ nomCost Tm bg fg i (M i) := by
  have h : openMax (G i) (nomTable Tm bg fg i) ≤ 0 :=
    openMax_le ⟨M i, hM i⟩ fun ℓ hℓ => by
      have := nomCostRow_nonneg (T := Tm i) (hbg0 i ℓ hℓ) (hfg0 i ℓ)
      simp only [nomTable, nomCost]; linarith
  simp only [nomTable] at h ⊢
  linarith

/-- **The nominal credits are at most `3 k L_s`** (line 588). Under the hypotheses of
`maxWeight_nom`, the least nonnegative supporting credits of a maximum-weight matching of the
nominal table satisfy `0 ≤ p j ≤ 3 k L_s`. -/
theorem nom_credits_le (hk : 2 ≤ k) {G : Fin k → Fin k → Prop} {Tm : Fin k → TemplateView k}
    {bg : Fin k → Fin k → ℝ} {fg : Fin k → Fin k → List ℝ}
    (hshort : ∀ i, L_short k / 2 ≤ (Tm i).tv (L_short k)) (hbg0 : ∀ i ℓ, G i ℓ → 0 ≤ bg i ℓ)
    (hfg : ∀ i ℓ, (fg i ℓ).length ≤ 2 ∧
      ∀ c ∈ fg i ℓ, 0 ≤ c ∧ c ≤ F_cap k * (N_slots k : ℝ)⁻¹ ^ 5000)
    {Me : Equiv.Perm (Fin k)} (hMe : IsOpenMatching G Me)
    (hentry : ∀ i, bg i (Me i) < 3 * F_cap k * (N_slots k : ℝ)⁻¹ ^ 8)
    {M : Equiv.Perm (Fin k)} (hM : IsMaxWeight G (nomTable Tm bg fg) M) {p : Fin k → ℝ}
    (hp : IsLeastCredits G (nomTable Tm bg fg) M p) (j : Fin k) :
    0 ≤ p j ∧ p j ≤ 3 * (k : ℝ) * L_short k := by
  have hnn : ∀ i ℓ, G i ℓ → 0 ≤ nomCost Tm bg fg i ℓ := fun i ℓ hℓ =>
    nomCostRow_nonneg (hbg0 i ℓ hℓ) fun c hc => ((hfg i ℓ).2 c hc).1
  have hW := maxWeight_nom hk hshort hbg0 hfg hMe hentry hM
  have harc : ∀ i ℓ, G i ℓ → nomTable Tm bg fg i ℓ - nomTable Tm bg fg i (M i)
      ≤ nomCost Tm bg fg i (M i) := fun i ℓ hℓ => by
    have := hnn i ℓ hℓ; simp only [nomTable]; linarith
  have h1 := least_credits_le_sum hp (fun i => hnn i (M i) (hM.1 i)) harc j
  have hsumM : ∑ i, nomCost Tm bg fg i (M i) ≤ ∑ i, nomCost Tm bg fg i (Me i) := by
    have h2 := hM.2 Me hMe
    simp only [nomTable, Finset.sum_neg_distrib] at h2
    linarith
  exact ⟨hp.1 j, h1.trans (hsumM.trans hW.2.1)⟩

/-- **The nominal matching for the parked background** (lines 566–588). Take the background
debits of the parking, `bgDebit G pre c slots b ℓB ℓfix`, under the hypotheses of
`bgDebit_entry_lt`. If every buyer values the short prefix at least `L_s / 2` and each label
carries at most two foreground terms of cost in `[0, F N⁻⁵⁰⁰⁰]`, then any maximum-weight
matching `M` of the nominal table uses no clipped term, has nominal cost at most `3 k L_s` in
every row, and has least supporting credits in `[0, 3 k L_s]`. -/
theorem nominal_matching_parked (hk : 2 ≤ k) {G : Fin k → Fin k → Prop}
    {pre : Fin k → Fin k → ℝ} {c : Fin k → Fin (N_slots k) → ℝ}
    {slots : Fin k → Finset (Fin (N_slots k))} {b : Fin k → ℝ} {ℓB ℓfix : Fin k} {cnt : ℕ}
    (hcard : ∀ ℓ, (slots ℓ).card = cnt)
    (hc : ∀ i s, 0 ≤ c i s ∧ c i s ≤ F_cap k * (N_slots k : ℝ)⁻¹ ^ 5000)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 2 * F_cap k * (N_slots k : ℝ)⁻¹ ^ 1000)
    {Me : Equiv.Perm (Fin k)} (hMe : IsOpenMatching G Me)
    (hentry : ∀ i, openMax (G i) (pre i) - pre i (Me i) ≤ tau k)
    {Tm : Fin k → TemplateView k} {fg : Fin k → Fin k → List ℝ}
    (hshort : ∀ i, L_short k / 2 ≤ (Tm i).tv (L_short k))
    (hfg : ∀ i ℓ, (fg i ℓ).length ≤ 2 ∧
      ∀ c ∈ fg i ℓ, 0 ≤ c ∧ c ≤ F_cap k * (N_slots k : ℝ)⁻¹ ^ 5000)
    {M : Equiv.Perm (Fin k)}
    (hM : IsMaxWeight G (nomTable Tm (bgDebit G pre c slots b ℓB ℓfix) fg) M)
    {p : Fin k → ℝ} (hp : IsLeastCredits G (nomTable Tm (bgDebit G pre c slots b ℓB ℓfix) fg) M p) :
    (∀ i, nomCost Tm (bgDebit G pre c slots b ℓB ℓfix) fg i (M i) ≤ 3 * (k : ℝ) * L_short k ∧
      bgDebit G pre c slots b ℓB ℓfix i (M i) < (Tm i).tv (L_long k) ∧
      (Tm i).clip (bgDebit G pre c slots b ℓB ℓfix i (M i))
        = bgDebit G pre c slots b ℓB ℓfix i (M i)) ∧
    ∀ j, 0 ≤ p j ∧ p j ≤ 3 * (k : ℝ) * L_short k := by
  have hbg0 : ∀ i ℓ, G i ℓ → 0 ≤ bgDebit G pre c slots b ℓB ℓfix i ℓ := fun _ _ h =>
    bgDebit_nonneg h
  have hent : ∀ i, bgDebit G pre c slots b ℓB ℓfix i (Me i)
      < 3 * F_cap k * (N_slots k : ℝ)⁻¹ ^ 8 :=
    bgDebit_entry_lt hk hcard hc hb (Me := ⇑Me) hMe hentry
  exact ⟨(maxWeight_nom hk hshort hbg0 hfg hMe hent hM).2.2.2,
    nom_credits_le hk hshort hbg0 hfg hMe hent hM hp⟩

end NominalCredits

/-! ## Cyclic credit transfers (lines 589–597) -/

section Transfers

variable {k : ℕ}

/-- The previous label `j - 1` in cyclic order. -/
def prevL (j : Fin k) : Fin k := ⟨(j.val + k - 1) % k, Nat.mod_lt _ j.pos⟩

/-- The next label `j + 1` in cyclic order. -/
def nextL (j : Fin k) : Fin k := ⟨(j.val + 1) % k, Nat.mod_lt _ j.pos⟩

theorem prevL_val (j : Fin k) : (prevL j).val = if j.val = 0 then k - 1 else j.val - 1 := by
  have hk := j.pos
  have hj := j.isLt
  unfold prevL
  simp only
  split_ifs with h
  · rw [h, zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · rw [show j.val + k - 1 = (j.val - 1) + k by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

theorem nextL_val (j : Fin k) : (nextL j).val = if j.val + 1 = k then 0 else j.val + 1 := by
  have hj := j.isLt
  unfold nextL
  simp only
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem prevL_eq_iff (j ℓ : Fin k) : prevL ℓ = j ↔ ℓ = nextL j := by
  rw [Fin.ext_iff, Fin.ext_iff, prevL_val, nextL_val]
  have := ℓ.isLt
  have := j.isLt
  split_ifs <;> omega

theorem prevL_nextL (j : Fin k) : prevL (nextL j) = j := (prevL_eq_iff j (nextL j)).2 rfl

theorem nextL_ne (hk : 2 ≤ k) (j : Fin k) : nextL j ≠ j := by
  rw [Ne, Fin.ext_iff, nextL_val]
  have := j.isLt
  split_ifs <;> omega

theorem prevL_ne (hk : 2 ≤ k) (j : Fin k) : prevL j ≠ j := by
  rw [Ne, Fin.ext_iff, prevL_val]
  have := j.isLt
  split_ifs <;> omega

/-- The mean credit `p̄ = (∑ j, p j) / k`. -/
noncomputable def pbar (p : Fin k → ℝ) : ℝ := (∑ j, p j) / k

/-- The credits extended by zero to all natural indices. -/
noncomputable def pext (p : Fin k → ℝ) (m : ℕ) : ℝ := if h : m < k then p ⟨m, h⟩ else 0

/-- The unnormalized transfer `z_j = (j + 1) p̄ - ∑_{m ≤ j} p_m`. -/
noncomputable def zpre (p : Fin k → ℝ) (j : Fin k) : ℝ :=
  ((j.val + 1 : ℕ) : ℝ) * pbar p - ∑ m ∈ range (j.val + 1), pext p m

/-- **The transfers** `y_j = z_j - min z`, sent from label `j` to label `j + 1`. -/
noncomputable def transferY (p : Fin k → ℝ) (j : Fin k) : ℝ :=
  zpre p j - ⨅ m, zpre p m

theorem pext_val (p : Fin k → ℝ) (j : Fin k) : pext p j.val = p j := by
  simp [pext, j.isLt]

theorem pext_nonneg {p : Fin k → ℝ} (hp0 : ∀ j, 0 ≤ p j) (m : ℕ) : 0 ≤ pext p m := by
  unfold pext; split_ifs
  · exact hp0 _
  · exact le_rfl

theorem sum_range_pext (p : Fin k → ℝ) : ∑ m ∈ range k, pext p m = ∑ j, p j := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => pext_val p j

theorem k_mul_pbar (hk : 0 < k) (p : Fin k → ℝ) : (k : ℝ) * pbar p = ∑ j, p j := by
  have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold pbar; field_simp

theorem zpre_prev (p : Fin k → ℝ) (j : Fin k) : zpre p (prevL j) - zpre p j = p j - pbar p := by
  have hk := j.pos
  have hj := j.isLt
  have hpv := prevL_val j
  unfold zpre
  by_cases h : j.val = 0
  · simp only [h, ↓reduceIte] at hpv
    have hv : (prevL j).val + 1 = k := by omega
    rw [hv, sum_range_pext, ← k_mul_pbar hk, h, zero_add, Finset.sum_range_one]
    have : pext p 0 = p j := by rw [← h, pext_val]
    rw [this]; push_cast; ring
  · simp only [h, ↓reduceIte] at hpv
    have hv : (prevL j).val + 1 = j.val := by omega
    rw [hv, Finset.sum_range_succ, pext_val]
    push_cast; ring

/-- Prefix sums of nonnegative terms are monotone. -/
theorem sum_range_pext_mono {p : Fin k → ℝ} (hp0 : ∀ j, 0 ≤ p j) {a b : ℕ} (h : a ≤ b) :
    ∑ m ∈ range a, pext p m ≤ ∑ m ∈ range b, pext p m :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h)
    fun m _ _ => pext_nonneg hp0 m

/-- Any two unnormalized transfers differ by at most the total credit. -/
theorem zpre_sub_le {p : Fin k → ℝ} (hp0 : ∀ j, 0 ≤ p j) (j j' : Fin k) :
    zpre p j - zpre p j' ≤ ∑ m, p m := by
  have hk := j.pos
  have hpb : 0 ≤ pbar p := by
    unfold pbar; exact div_nonneg (Finset.sum_nonneg fun m _ => hp0 m) (Nat.cast_nonneg k)
  have hkp := k_mul_pbar hk p
  have hjk : ((j.val + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast j.isLt
  have hj'k : j'.val + 1 ≤ k := j'.isLt
  have hA0 : 0 ≤ ∑ m ∈ range (j.val + 1), pext p m :=
    Finset.sum_nonneg fun m _ => pext_nonneg hp0 m
  have hAk : ∑ m ∈ range (j'.val + 1), pext p m ≤ ∑ m, p m := by
    rw [← sum_range_pext]; exact sum_range_pext_mono hp0 hj'k
  have hj'0 : 0 ≤ ((j'.val + 1 : ℕ) : ℝ) * pbar p := by positivity
  unfold zpre
  rcases le_total j'.val j.val with h | h
  · have hA := sum_range_pext_mono hp0 (Nat.succ_le_succ h)
    have h1 := mul_le_mul_of_nonneg_right hjk hpb
    linarith
  · have h1 : ((j.val + 1 : ℕ) : ℝ) * pbar p ≤ ((j'.val + 1 : ℕ) : ℝ) * pbar p :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ h) hpb
    linarith

/-- **Cyclic credit transfers** (lines 589–597). For nonnegative credits `p ≤ P_max`, the
transfers `y` realize the differences from the mean, `y_{j-1} - y_j = p_j - p̄`, they are
nonnegative with minimum zero, and `y_j ≤ ∑ p ≤ k P_max`. -/
theorem cyclic_transfers (hk : 2 ≤ k) {p : Fin k → ℝ} {Pmax : ℝ} (hp0 : ∀ j, 0 ≤ p j)
    (hpP : ∀ j, p j ≤ Pmax) :
    (∀ j : Fin k, transferY p ⟨(j.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩ - transferY p j
        = p j - pbar p) ∧
      (∀ j, 0 ≤ transferY p j) ∧ (∃ j₀, transferY p j₀ = 0) ∧
      (∀ j, transferY p j ≤ ∑ m, p m) ∧ (∀ j, transferY p j ≤ (k : ℝ) * Pmax) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hbdd : BddBelow (Set.range (zpre p)) := (Set.finite_range _).bddBelow
  obtain ⟨j₀, hj₀⟩ := exists_eq_ciInf_of_finite (f := zpre p)
  have hbound : ∀ j, transferY p j ≤ ∑ m, p m := fun j => by
    unfold transferY; rw [← hj₀]; exact zpre_sub_le hp0 j j₀
  have hsumP : ∑ m, p m ≤ (k : ℝ) * Pmax := by
    have h1 := Finset.sum_le_sum fun m (_ : m ∈ univ) => hpP m
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  refine ⟨fun j => ?_, fun j => ?_, ⟨j₀, ?_⟩, hbound, fun j => (hbound j).trans hsumP⟩
  · have := zpre_prev p j
    unfold transferY prevL at *
    linarith
  · unfold transferY; linarith [ciInf_le hbdd j]
  · unfold transferY; rw [hj₀, sub_self]

/-- With `P_max = 3 k L_s`, the transfers are at most `3 k² L_s < F - F N⁻⁵⁰⁰⁰`, so each fits
strictly inside the payment parent of its label. -/
theorem transfers_fit (hk : 2 ≤ k) {p : Fin k → ℝ}
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 3 * (k : ℝ) * L_short k)
    (j : Fin k) :
    0 ≤ transferY p j ∧ transferY p j ≤ 3 * (k : ℝ) ^ 2 * L_short k ∧
      3 * (k : ℝ) ^ 2 * L_short k < F_cap k - F_cap k * (N_slots k : ℝ)⁻¹ ^ 5000 := by
  have h := cyclic_transfers hk (fun j => (hp j).1) (fun j => (hp j).2)
  refine ⟨h.2.1 j, ?_, three_k_sq_L_short_lt hk⟩
  have := h.2.2.2.2 j
  have e : (k : ℝ) * (3 * (k : ℝ) * L_short k) = 3 * (k : ℝ) ^ 2 * L_short k := by ring
  linarith

end Transfers

/-! ## Two lists and a witness (lines 601–624) -/

section Alignment

variable {k : ℕ}

/-- A template prefix for the target `x`, recorded by its reference length `t_i(x)` and its
value to the buyer, which is the clipped target. -/
noncomputable def tmplPiece (T : TemplateView k) (x : ℝ) : ℝ × ℝ := (T.nom x, T.clip x)

/-- The first list for the tested edge `ij` with `a = M(i)`: the template prefixes for the
debits of `j`, the payment `P_{a-1}` entering `a` and the payment `P_j` leaving `j`. Pieces are
recorded as (reference length, value to buyer `i`). -/
noncomputable def list1 (T : TemplateView k) (bg : Fin k → ℝ) (fg : Fin k → List ℝ)
    (y payV : Fin k → ℝ) (a j : Fin k) : List (ℝ × ℝ) :=
  tmplPiece T (bg j) ::
    ((fg j).map (tmplPiece T) ++ [(y (prevL a), payV (prevL a)), (y j, payV j)])

/-- The second list: the template prefixes for the debits of `a = M(i)`, the payment
`P_{j-1}` entering `j` and the payment `P_a` leaving `a`. -/
noncomputable def list2 (T : TemplateView k) (bg : Fin k → ℝ) (fg : Fin k → List ℝ)
    (y payV : Fin k → ℝ) (a j : Fin k) : List (ℝ × ℝ) :=
  tmplPiece T (bg a) ::
    ((fg a).map (tmplPiece T) ++ [(y (prevL j), payV (prevL j)), (y a, payV a)])

/-- The total reference length of a list. -/
def refSum (L : List (ℝ × ℝ)) : ℝ := (L.map Prod.fst).sum

/-- The total value of a list to the buyer. -/
def valSum (L : List (ℝ × ℝ)) : ℝ := (L.map Prod.snd).sum

/-- A row with payments: label `ℓ` receives the payment of `ℓ - 1` and sends its own. -/
def payRow (base pay : Fin k → ℝ) (ℓ : Fin k) : ℝ := base ℓ + pay (prevL ℓ) - pay ℓ

/-- The actual paid row: a row constant `C` minus the background and foreground debits, with
the payments, whose values to the buyer are `payV`. -/
def paidRow (C : ℝ) (bg : Fin k → ℝ) (fg : Fin k → List ℝ) (payV : Fin k → ℝ) : Fin k → ℝ :=
  payRow (fun ℓ => C - bg ℓ - (fg ℓ).sum) payV

/-- The nominal row, `-nomCostRow`. -/
noncomputable def nomRow (T : TemplateView k) (bg : Fin k → ℝ) (fg : Fin k → List ℝ)
    (ℓ : Fin k) : ℝ :=
  -nomCostRow T bg fg ℓ

theorem nomTable_eq_nomRow (Tm : Fin k → TemplateView k) (bg : Fin k → Fin k → ℝ)
    (fg : Fin k → Fin k → List ℝ) (i ℓ : Fin k) :
    nomTable Tm bg fg i ℓ = nomRow (Tm i) (bg i) (fg i) ℓ := rfl

theorem length_list1 (T : TemplateView k) (bg : Fin k → ℝ) (fg : Fin k → List ℝ)
    (y payV : Fin k → ℝ) (a j : Fin k) :
    (list1 T bg fg y payV a j).length = (fg j).length + 3 := by
  simp [list1]

theorem length_list2 (T : TemplateView k) (bg : Fin k → ℝ) (fg : Fin k → List ℝ)
    (y payV : Fin k → ℝ) (a j : Fin k) :
    (list2 T bg fg y payV a j).length = (fg a).length + 3 := by
  simp [list2]

theorem refSum_list1 (T : TemplateView k) (bg : Fin k → ℝ) (fg : Fin k → List ℝ)
    (y payV : Fin k → ℝ) (a j : Fin k) :
    refSum (list1 T bg fg y payV a j)
      = T.nom (bg j) + ((fg j).map T.nom).sum + y (prevL a) + y j := by
  simp [refSum, list1, tmplPiece, List.map_map, Function.comp_def]; ring

theorem refSum_list2 (T : TemplateView k) (bg : Fin k → ℝ) (fg : Fin k → List ℝ)
    (y payV : Fin k → ℝ) (a j : Fin k) :
    refSum (list2 T bg fg y payV a j)
      = T.nom (bg a) + ((fg a).map T.nom).sum + y (prevL j) + y a := by
  simp [refSum, list2, tmplPiece, List.map_map, Function.comp_def]; ring

theorem valSum_list1 (T : TemplateView k) (bg : Fin k → ℝ) (fg : Fin k → List ℝ)
    (y payV : Fin k → ℝ) (a j : Fin k) :
    valSum (list1 T bg fg y payV a j)
      = T.clip (bg j) + ((fg j).map T.clip).sum + payV (prevL a) + payV j := by
  simp [valSum, list1, tmplPiece, List.map_map, Function.comp_def]; ring

theorem valSum_list2 (T : TemplateView k) (bg : Fin k → ℝ) (fg : Fin k → List ℝ)
    (y payV : Fin k → ℝ) (a j : Fin k) :
    valSum (list2 T bg fg y payV a j)
      = T.clip (bg a) + ((fg a).map T.clip).sum + payV (prevL j) + payV a := by
  simp [valSum, list2, tmplPiece, List.map_map, Function.comp_def]; ring

/-- **The reference lengths of the two lists differ by the nominal supported slack** (line 603).
-/
theorem refSum_list_sub (T : TemplateView k) (bg : Fin k → ℝ) (fg : Fin k → List ℝ)
    (y payV p : Fin k → ℝ) (pb : ℝ) (hy : ∀ ℓ, y (prevL ℓ) - y ℓ = p ℓ - pb) (a j : Fin k) :
    refSum (list1 T bg fg y payV a j) - refSum (list2 T bg fg y payV a j)
      = nomRow T bg fg a + p a - p j - nomRow T bg fg j := by
  rw [refSum_list1, refSum_list2]
  unfold nomRow nomCostRow
  have := hy a
  have := hy j
  linarith

/-- In particular, for the nominal table and matching `M` with `a = M i`, the difference is
`supportedSlack`, and it is nonnegative when the credits support `M`. -/
theorem refSum_list_sub_slack {G : Fin k → Fin k → Prop} (Tm : Fin k → TemplateView k)
    (bg : Fin k → Fin k → ℝ) (fg : Fin k → Fin k → List ℝ) (M : Equiv.Perm (Fin k))
    (p : Fin k → ℝ) (hp : Supports G (nomTable Tm bg fg) M p) (y payV : Fin k → ℝ) (pb : ℝ)
    (hy : ∀ ℓ, y (prevL ℓ) - y ℓ = p ℓ - pb) {i j : Fin k} (hij : G i j) :
    refSum (list1 (Tm i) (bg i) (fg i) y payV (M i) j)
        - refSum (list2 (Tm i) (bg i) (fg i) y payV (M i) j)
      = supportedSlack (nomTable Tm bg fg) M p i j ∧
      0 ≤ supportedSlack (nomTable Tm bg fg) M p i j := by
  refine ⟨?_, supportedSlack_nonneg hp hij⟩
  rw [refSum_list_sub _ _ _ _ _ _ _ hy]
  rfl

/-- The foreground terms are never clipped. -/
theorem fg_clip_sum {T : TemplateView k} {l : List ℝ} (h : ∀ c ∈ l, c ≤ T.tv (L_long k)) :
    (l.map T.clip).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.map_cons, List.sum_cons, TemplateView.clip_of_le (h c (List.mem_cons_self ..)),
      ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')]

/-- **The values of the two lists differ by the paid gap minus the clipped amount** (line 606).
Here `a = M(i)` has an unclipped background debit and no foreground term is clipped. -/
theorem valSum_list_sub (T : TemplateView k) (bg : Fin k → ℝ) (fg : Fin k → List ℝ)
    (y payV : Fin k → ℝ) (C : ℝ) {a j : Fin k} (ha : bg a ≤ T.tv (L_long k))
    (hfg : ∀ ℓ, ∀ c ∈ fg ℓ, c ≤ T.tv (L_long k)) :
    valSum (list1 T bg fg y payV a j) - valSum (list2 T bg fg y payV a j)
      = (paidRow C bg fg payV a - paidRow C bg fg payV j) - (bg j - T.clip (bg j)) := by
  rw [valSum_list1, valSum_list2, fg_clip_sum (hfg j), fg_clip_sum (hfg a),
    TemplateView.clip_of_le ha]
  unfold paidRow payRow
  ring

/-- **The same difference in buyer `i`'s values is at most `g_{ij}`**, with equality when the
debit of `j` is unclipped (line 606). -/
theorem valSum_list_sub_le (T : TemplateView k) (bg : Fin k → ℝ) (fg : Fin k → List ℝ)
    (y payV : Fin k → ℝ) (C : ℝ) {a j : Fin k} (ha : bg a ≤ T.tv (L_long k))
    (hfg : ∀ ℓ, ∀ c ∈ fg ℓ, c ≤ T.tv (L_long k)) :
    valSum (list1 T bg fg y payV a j) - valSum (list2 T bg fg y payV a j)
      ≤ paidRow C bg fg payV a - paidRow C bg fg payV j ∧
    (bg j ≤ T.tv (L_long k) →
      valSum (list1 T bg fg y payV a j) - valSum (list2 T bg fg y payV a j)
        = paidRow C bg fg payV a - paidRow C bg fg payV j) := by
  rw [valSum_list_sub T bg fg y payV C ha hfg]
  refine ⟨by linarith [TemplateView.clip_le (T := T) (bg j)], fun h => ?_⟩
  rw [TemplateView.clip_of_le h]; ring

/-- **Both lists fit in the spare** (line 612). Each list has at most five pieces, each of
reference length in `[0, max L_ℓ (3 k² L_s)]`, so its total reference length is at most
`5 max L_ℓ (3 k² L_s) < F - F N⁻⁵⁰⁰⁰`. -/
theorem lists_fit (hk : 2 ≤ k) (T : TemplateView k) (bg : Fin k → ℝ) (fg : Fin k → List ℝ)
    (y payV : Fin k → ℝ) (a j : Fin k) (hbga : 0 ≤ bg a) (hbgj : 0 ≤ bg j)
    (hfg : ∀ ℓ, (fg ℓ).length ≤ 2 ∧ ∀ c ∈ fg ℓ, 0 ≤ c)
    (hy : ∀ ℓ, 0 ≤ y ℓ ∧ y ℓ ≤ 3 * (k : ℝ) ^ 2 * L_short k) :
    (list1 T bg fg y payV a j).length ≤ 5 ∧ (list2 T bg fg y payV a j).length ≤ 5 ∧
    0 ≤ refSum (list1 T bg fg y payV a j) ∧
    refSum (list1 T bg fg y payV a j) ≤ 5 * max (L_long k) (3 * (k : ℝ) ^ 2 * L_short k) ∧
    0 ≤ refSum (list2 T bg fg y payV a j) ∧
    refSum (list2 T bg fg y payV a j) ≤ 5 * max (L_long k) (3 * (k : ℝ) ^ 2 * L_short k) ∧
    5 * max (L_long k) (3 * (k : ℝ) ^ 2 * L_short k)
      < F_cap k - F_cap k * (N_slots k : ℝ)⁻¹ ^ 5000 := by
  have hB : max (L_long k) (3 * (k : ℝ) ^ 2 * L_short k) = L_long k := max_piece_eq hk
  have hL := L_long_nonneg k
  have hyL : ∀ ℓ, y ℓ ≤ L_long k := fun ℓ => (hy ℓ).2.trans (three_k_sq_L_short_le hk)
  have hfgS : ∀ ℓ, ((fg ℓ).map T.nom).sum ≤ 2 * L_long k := fun ℓ =>
    fg_nom_sum_le hL (hfg ℓ).1 fun c hc => TemplateView.nom_le_long ((hfg ℓ).2 c hc)
  have hfg0 : ∀ ℓ, 0 ≤ ((fg ℓ).map T.nom).sum := fun ℓ => List.sum_nonneg fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact TemplateView.nom_nonneg ((hfg ℓ).2 c hc)
  have hnom : ∀ ℓ, 0 ≤ bg ℓ → 0 ≤ T.nom (bg ℓ) ∧ T.nom (bg ℓ) ≤ L_long k := fun _ h =>
    ⟨TemplateView.nom_nonneg h, TemplateView.nom_le_long h⟩
  rw [hB, length_list1, length_list2, refSum_list1, refSum_list2]
  refine ⟨by have := (hfg j).1; omega, by have := (hfg a).1; omega, ?_, ?_, ?_, ?_,
    by rw [← hB]; exact five_max_lt hk⟩
  · linarith [hnom j hbgj, hfg0 j, hy (prevL a), hy j]
  · linarith [hnom j hbgj, hfgS j, hyL (prevL a), hyL j]
  · linarith [hnom a hbga, hfg0 a, hy (prevL j), hy a]
  · linarith [hnom a hbga, hfgS a, hyL (prevL j), hyL a]

/-- The values of the spare mates of pieces with reference lengths `ρs`, aligned in order from
position `s` of the spare. Here `w ℓ` is the buyer's value of the spare prefix of reference
length `ℓ`, recorded at one endpoint per cumulative target. A piece of length zero gets the
empty mate. -/
noncomputable def mateVals (w : ℝ → ℝ) : ℝ → List ℝ → List ℝ
  | _, [] => []
  | s, ρ :: ρs => (w (s + ρ) - w s) :: mateVals w (s + ρ) ρs

theorem mateVals_length (w : ℝ → ℝ) (s : ℝ) (ρs : List ℝ) :
    (mateVals w s ρs).length = ρs.length := by
  induction ρs generalizing s with
  | nil => rfl
  | cons ρ ρs ih => simp [mateVals, ih]

/-- The mates of a list tile the spare from `s` to `s + ∑ ρs`. -/
theorem mateVals_sum (w : ℝ → ℝ) (s : ℝ) (ρs : List ℝ) :
    (mateVals w s ρs).sum = w (s + ρs.sum) - w s := by
  induction ρs generalizing s with
  | nil => simp [mateVals]
  | cons ρ ρs ih =>
    simp only [mateVals, List.sum_cons, ih]
    rw [add_assoc]; ring

/-- For the reference buyer, whose spare values equal reference lengths on `[0, cap]`, each
mate has the same reference length as its piece. -/
theorem mateVals_ref {wr : ℝ → ℝ} {cap : ℝ} (hwr : ∀ t, 0 ≤ t → t ≤ cap → wr t = t) {s : ℝ}
    {ρs : List ℝ} (hs : 0 ≤ s) (hρ : ∀ ρ ∈ ρs, 0 ≤ ρ) (hfit : s + ρs.sum ≤ cap) :
    mateVals wr s ρs = ρs := by
  induction ρs generalizing s with
  | nil => rfl
  | cons ρ ρs ih =>
    have hρ0 : 0 ≤ ρ := hρ ρ (List.mem_cons_self ..)
    have hρs : ∀ ρ' ∈ ρs, 0 ≤ ρ' := fun ρ' h => hρ ρ' (List.mem_cons_of_mem _ h)
    have hsum0 : 0 ≤ ρs.sum := List.sum_nonneg hρs
    simp only [List.sum_cons] at hfit
    simp only [mateVals]
    rw [hwr (s + ρ) (by linarith) (by linarith), hwr s hs (by linarith),
      ih (by linarith) hρs (by linarith)]
    ring_nf

theorem sum_zip_sub_snd (l m : List ℝ) (h : l.length = m.length) :
    ((l.zip m).map (fun q => q.2 - q.1)).sum = m.sum - l.sum := by
  induction l generalizing m with
  | nil => cases m <;> simp_all
  | cons x l ih =>
    cases m with
    | nil => simp at h
    | cons y m =>
      simp only [List.length_cons, add_left_inj] at h
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, ih m h]
      ring

theorem sum_zip_sub_fst (l m : List ℝ) (h : l.length = m.length) :
    ((l.zip m).map (fun q => q.1 - q.2)).sum = l.sum - m.sum := by
  induction l generalizing m with
  | nil => cases m <;> simp_all
  | cons x l ih =>
    cases m with
    | nil => simp at h
    | cons y m =>
      simp only [List.length_cons, add_left_inj] at h
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, ih m h]
      ring

/-- **The alignment inequality** (line 617). Align each list from the start of the spare.
The interval `E` between the two endpoints is worth `w (refSum L1) - w (refSum L2)` to the
buyer. If the values of the lists differ by at most `g`, then `v(E) - g` is at most the sum of
the discrepancies `v(Z') - v(Z)` over the first list and `v(Z) - v(Z')` over the second. -/
theorem alignment_ineq (L1 L2 : List (ℝ × ℝ)) (w : ℝ → ℝ) {g : ℝ}
    (hval : valSum L1 - valSum L2 ≤ g) :
    (w (refSum L1) - w (refSum L2)) - g ≤
      (((L1.map Prod.snd).zip (mateVals w 0 (L1.map Prod.fst))).map
          (fun q => q.2 - q.1)).sum +
        (((L2.map Prod.snd).zip (mateVals w 0 (L2.map Prod.fst))).map
          (fun q => q.1 - q.2)).sum := by
  rw [sum_zip_sub_snd _ _ (by simp [mateVals_length]),
    sum_zip_sub_fst _ _ (by simp [mateVals_length]), mateVals_sum, mateVals_sum, zero_add,
    zero_add]
  unfold valSum at hval
  unfold refSum
  linarith

/-- A list sum of at least `X > 0` over at most `n` terms has a term at least `X / n`. -/
theorem exists_ge_of_sum_ge {α : Type*} (l : List α) (f : α → ℝ) {X : ℝ} {n : ℕ}
    (hX : 0 < X) (hlen : l.length ≤ n) (hsum : X ≤ (l.map f).sum) :
    ∃ q ∈ l, X / n ≤ f q := by
  by_contra hcon
  have hlt : ∀ q ∈ l, f q < X / n := fun q hq => by
    by_contra h
    exact hcon ⟨q, hq, not_lt.mp h⟩
  cases l with
  | nil => simp at hsum; linarith
  | cons q t =>
    have hn : (0 : ℝ) < n := by
      have : 0 < n := by simp at hlen; omega
      exact_mod_cast this
    have hq := hlt q (List.mem_cons_self ..)
    have ht := List.sum_le_length_nsmul (t.map f) (X / n) fun x hx => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact (hlt r (List.mem_cons_of_mem _ hr)).le
    rw [List.length_map, nsmul_eq_mul] at ht
    simp only [List.map_cons, List.sum_cons] at hsum
    have hlen' : ((t.length + 1 : ℕ) : ℝ) ≤ n := by
      simp only [List.length_cons] at hlen; exact_mod_cast hlen
    have hXn : 0 < X / n := div_pos hX hn
    have h1 : ((t.length + 1 : ℕ) : ℝ) * (X / n) ≤ n * (X / n) :=
      mul_le_mul_of_nonneg_right hlen' hXn.le
    rw [mul_div_cancel₀ X hn.ne'] at h1
    push_cast at h1
    linarith

/-- A sum of terms is at most the sum of their bounds. -/
theorem list_sum_map_le {α : Type*} (l : List α) {f g : α → ℝ} (h : ∀ q ∈ l, f q ≤ g q) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons q t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h q (List.mem_cons_self ..))
      (ih fun r hr => h r (List.mem_cons_of_mem _ hr))

/-- **A positive left side yields a witness** (lines 619–621). If `v(E) - g > 0` and the two
lists have at most ten pieces in total, then some piece and its spare mate differ in value by
at least `(v(E) - g) / 10 ≥ (v(E) - g) / (8 N)`. The pairs are listed as (value of the piece,
value of its mate). -/
theorem alignment_witness (hk : 2 ≤ k) (L1 L2 : List (ℝ × ℝ)) (w : ℝ → ℝ) {g : ℝ}
    (hval : valSum L1 - valSum L2 ≤ g) (hlen : L1.length + L2.length ≤ 10)
    (hpos : 0 < (w (refSum L1) - w (refSum L2)) - g) :
    ∃ q ∈ (L1.map Prod.snd).zip (mateVals w 0 (L1.map Prod.fst)) ++
        (L2.map Prod.snd).zip (mateVals w 0 (L2.map Prod.fst)),
      ((w (refSum L1) - w (refSum L2)) - g) / 10 ≤ |q.1 - q.2| ∧
      ((w (refSum L1) - w (refSum L2)) - g) / (8 * (N_slots k : ℝ)) ≤ |q.1 - q.2| := by
  set X := (w (refSum L1) - w (refSum L2)) - g with hX
  set Z1 := (L1.map Prod.snd).zip (mateVals w 0 (L1.map Prod.fst))
  set Z2 := (L2.map Prod.snd).zip (mateVals w 0 (L2.map Prod.fst))
  have hineq := alignment_ineq L1 L2 w hval
  have h1 := list_sum_map_le Z1 (f := fun q => q.2 - q.1) (g := fun q => |q.1 - q.2|)
    fun q _ => by rw [abs_sub_comm]; exact le_abs_self _
  have h2 := list_sum_map_le Z2 (f := fun q => q.1 - q.2) (g := fun q => |q.1 - q.2|)
    fun q _ => le_abs_self _
  have hsum : X ≤ ((Z1 ++ Z2).map fun q => |q.1 - q.2|).sum := by
    rw [List.map_append, List.sum_append]; linarith
  have hZlen : (Z1 ++ Z2).length ≤ 10 := by
    simp only [Z1, Z2, List.length_append, List.length_zip, List.length_map, mateVals_length,
      min_self]
    exact hlen
  obtain ⟨q, hq, hge⟩ := exists_ge_of_sum_ge (Z1 ++ Z2) (fun q => |q.1 - q.2|) hpos hZlen hsum
  refine ⟨q, hq, by exact_mod_cast hge, ?_⟩
  have h10 : X / (8 * (N_slots k : ℝ)) ≤ X / 10 :=
    div_le_div_of_nonneg_left hpos.le (by norm_num) (ten_le_eight_N hk)
  push_cast at hge
  linarith

/-- The two lists of a tested edge have at most ten pieces in total. -/
theorem lists_length_le (T : TemplateView k) (bg : Fin k → ℝ) (fg : Fin k → List ℝ)
    (y payV : Fin k → ℝ) (a j : Fin k) (hfg : ∀ ℓ, (fg ℓ).length ≤ 2) :
    (list1 T bg fg y payV a j).length + (list2 T bg fg y payV a j).length ≤ 10 := by
  rw [length_list1, length_list2]
  have := hfg a
  have := hfg j
  omega

/-- The pieces of the first list have nonnegative reference lengths. -/
theorem list1_ref_nonneg {T : TemplateView k} {bg : Fin k → ℝ} {fg : Fin k → List ℝ}
    {y payV : Fin k → ℝ} {a j : Fin k} (hbgj : 0 ≤ bg j)
    (hfg0 : ∀ ℓ, ∀ c ∈ fg ℓ, 0 ≤ c) (hy0 : ∀ ℓ, 0 ≤ y ℓ) :
    ∀ q ∈ list1 T bg fg y payV a j, 0 ≤ q.1 := by
  intro q hq
  simp only [list1, List.mem_cons, List.mem_append, List.mem_map] at hq
  rcases hq with rfl | ⟨c, hc, rfl⟩ | rfl | rfl | h
  · exact TemplateView.nom_nonneg hbgj
  · exact TemplateView.nom_nonneg (hfg0 j c hc)
  · exact hy0 _
  · exact hy0 _
  · cases h

/-- The pieces of the second list have nonnegative reference lengths. -/
theorem list2_ref_nonneg {T : TemplateView k} {bg : Fin k → ℝ} {fg : Fin k → List ℝ}
    {y payV : Fin k → ℝ} {a j : Fin k} (hbga : 0 ≤ bg a)
    (hfg0 : ∀ ℓ, ∀ c ∈ fg ℓ, 0 ≤ c) (hy0 : ∀ ℓ, 0 ≤ y ℓ) :
    ∀ q ∈ list2 T bg fg y payV a j, 0 ≤ q.1 := by
  intro q hq
  simp only [list2, List.mem_cons, List.mem_append, List.mem_map] at hq
  rcases hq with rfl | ⟨c, hc, rfl⟩ | rfl | rfl | h
  · exact TemplateView.nom_nonneg hbga
  · exact TemplateView.nom_nonneg (hfg0 a c hc)
  · exact hy0 _
  · exact hy0 _
  · cases h

/-- **Spare mates** (lines 609–614). Align both lists from the start of the spare. For the
reference buyer, whose spare values equal reference lengths on `[0, cap]`, every mate has the
reference length of its piece, and the interval `E` between the two endpoints has reference
length `refSum L1 - refSum L2`. For any buyer with spare values `w`, the mates of the first list
minus the mates of the second are worth `v(E) = w (refSum L1) - w (refSum L2)`. -/
theorem spare_alignment {wr : ℝ → ℝ} {cap : ℝ} (hwr : ∀ t, 0 ≤ t → t ≤ cap → wr t = t)
    (w : ℝ → ℝ) (L1 L2 : List (ℝ × ℝ)) (h1 : ∀ q ∈ L1, 0 ≤ q.1) (h2 : ∀ q ∈ L2, 0 ≤ q.1)
    (hfit1 : refSum L1 ≤ cap) (hfit2 : refSum L2 ≤ cap) :
    mateVals wr 0 (L1.map Prod.fst) = L1.map Prod.fst ∧
    mateVals wr 0 (L2.map Prod.fst) = L2.map Prod.fst ∧
    wr (refSum L1) - wr (refSum L2) = refSum L1 - refSum L2 ∧
    (mateVals w 0 (L1.map Prod.fst)).sum - (mateVals w 0 (L2.map Prod.fst)).sum
      = w (refSum L1) - w (refSum L2) := by
  have hm1 : ∀ ρ ∈ L1.map Prod.fst, 0 ≤ ρ := fun ρ hρ => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hρ
    exact h1 q hq
  have hm2 : ∀ ρ ∈ L2.map Prod.fst, 0 ≤ ρ := fun ρ hρ => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hρ
    exact h2 q hq
  have hR1 : 0 ≤ refSum L1 := List.sum_nonneg hm1
  have hR2 : 0 ≤ refSum L2 := List.sum_nonneg hm2
  refine ⟨mateVals_ref hwr le_rfl hm1 (by rw [zero_add]; exact hfit1),
    mateVals_ref hwr le_rfl hm2 (by rw [zero_add]; exact hfit2), ?_, ?_⟩
  · rw [hwr _ hR1 hfit1, hwr _ hR2 hfit2]
  · rw [mateVals_sum, mateVals_sum, zero_add, zero_add]
    unfold refSum
    ring

end Alignment

/-! ## The whole pricing step for one tested edge -/

section EdgePricing

variable {k : ℕ}

/-- **Pricing a tested edge** (lines 585–621). Suppose every buyer values the short prefix at
least `L_s / 2`, all debits are nonnegative, each label carries at most two foreground terms of
cost at most `F N⁻⁵⁰⁰⁰`, and the background debits at the entry matching are below `3 F N⁻⁸`.
Take a maximum-weight matching `M` of the nominal table, its least supporting credits `p` and
the cyclic transfers `y = transferY p`. Let row `i` value the payment prefixes at `payV`, have
row constant `C` and spare values `w`. Then for every open edge `ij` the two lists of the
alignment
* have at most ten pieces and fit strictly inside the spare,
* differ in reference length by the nominal supported slack, which is nonnegative,
* differ in buyer `i`'s values by at most the paid gap `g_{ij}`, and
* if `v_i(E_{ij}) - g_{ij} > 0`, contain a piece whose value differs from its spare mate's by
  at least `(v_i(E_{ij}) - g_{ij}) / (8 N)`. -/
theorem edge_pricing (hk : 2 ≤ k) {G : Fin k → Fin k → Prop} {Tm : Fin k → TemplateView k}
    {bg : Fin k → Fin k → ℝ} {fg : Fin k → Fin k → List ℝ}
    (hshort : ∀ i, L_short k / 2 ≤ (Tm i).tv (L_short k)) (hbg0 : ∀ i ℓ, G i ℓ → 0 ≤ bg i ℓ)
    (hfg : ∀ i ℓ, (fg i ℓ).length ≤ 2 ∧
      ∀ c ∈ fg i ℓ, 0 ≤ c ∧ c ≤ F_cap k * (N_slots k : ℝ)⁻¹ ^ 5000)
    {Me : Equiv.Perm (Fin k)} (hMe : IsOpenMatching G Me)
    (hentry : ∀ i, bg i (Me i) < 3 * F_cap k * (N_slots k : ℝ)⁻¹ ^ 8)
    {M : Equiv.Perm (Fin k)} (hM : IsMaxWeight G (nomTable Tm bg fg) M) {p : Fin k → ℝ}
    (hp : IsLeastCredits G (nomTable Tm bg fg) M p) (payV : Fin k → ℝ) (C : ℝ)
    (w : ℝ → ℝ) {i j : Fin k} (hij : G i j) :
    (list1 (Tm i) (bg i) (fg i) (transferY p) payV (M i) j).length
        + (list2 (Tm i) (bg i) (fg i) (transferY p) payV (M i) j).length ≤ 10 ∧
    refSum (list1 (Tm i) (bg i) (fg i) (transferY p) payV (M i) j)
      < F_cap k - F_cap k * (N_slots k : ℝ)⁻¹ ^ 5000 ∧
    refSum (list2 (Tm i) (bg i) (fg i) (transferY p) payV (M i) j)
      < F_cap k - F_cap k * (N_slots k : ℝ)⁻¹ ^ 5000 ∧
    refSum (list1 (Tm i) (bg i) (fg i) (transferY p) payV (M i) j)
        - refSum (list2 (Tm i) (bg i) (fg i) (transferY p) payV (M i) j)
      = supportedSlack (nomTable Tm bg fg) M p i j ∧
    0 ≤ supportedSlack (nomTable Tm bg fg) M p i j ∧
    valSum (list1 (Tm i) (bg i) (fg i) (transferY p) payV (M i) j)
        - valSum (list2 (Tm i) (bg i) (fg i) (transferY p) payV (M i) j)
      ≤ paidRow C (bg i) (fg i) payV (M i) - paidRow C (bg i) (fg i) payV j ∧
    (0 < (w (refSum (list1 (Tm i) (bg i) (fg i) (transferY p) payV (M i) j))
          - w (refSum (list2 (Tm i) (bg i) (fg i) (transferY p) payV (M i) j)))
        - (paidRow C (bg i) (fg i) payV (M i) - paidRow C (bg i) (fg i) payV j) →
      ∃ q ∈ ((list1 (Tm i) (bg i) (fg i) (transferY p) payV (M i) j).map Prod.snd).zip
            (mateVals w 0 ((list1 (Tm i) (bg i) (fg i) (transferY p) payV (M i) j).map
              Prod.fst)) ++
          ((list2 (Tm i) (bg i) (fg i) (transferY p) payV (M i) j).map Prod.snd).zip
            (mateVals w 0 ((list2 (Tm i) (bg i) (fg i) (transferY p) payV (M i) j).map
              Prod.fst)),
        ((w (refSum (list1 (Tm i) (bg i) (fg i) (transferY p) payV (M i) j))
            - w (refSum (list2 (Tm i) (bg i) (fg i) (transferY p) payV (M i) j)))
          - (paidRow C (bg i) (fg i) payV (M i) - paidRow C (bg i) (fg i) payV j))
            / (8 * (N_slots k : ℝ)) ≤ |q.1 - q.2|) := by
  have hpb := fun ℓ => nom_credits_le hk hshort hbg0 hfg hMe hentry hM hp ℓ
  have hy := fun ℓ => transfers_fit hk hpb ℓ
  have hcyc := (cyclic_transfers hk (fun ℓ => (hpb ℓ).1) (fun ℓ => (hpb ℓ).2)).1
  have hW := (maxWeight_nom hk hshort hbg0 hfg hMe hentry hM).2.2.2 i
  have hfgc : ∀ ℓ, ∀ c ∈ fg i ℓ, c ≤ (Tm i).tv (L_long k) := fun ℓ c hc =>
    (small_target hk (hshort i) ((hfg i ℓ).2 c hc).1
      ((((hfg i ℓ).2 c hc).2).trans_lt (fg_cost_lt hk))).1.le
  have hfit := lists_fit hk (Tm i) (bg i) (fg i) (transferY p) payV (M i) j
    (hbg0 i (M i) (hM.1 i)) (hbg0 i j hij)
    (fun ℓ => ⟨(hfg i ℓ).1, fun c hc => ((hfg i ℓ).2 c hc).1⟩)
    (fun ℓ => ⟨(hy ℓ).1, (hy ℓ).2.1⟩)
  have hslack := refSum_list_sub_slack (G := G) Tm bg fg M p hp.2.1 (transferY p) payV
    (pbar p) hcyc hij
  have hval := (valSum_list_sub_le (Tm i) (bg i) (fg i) (transferY p) payV C (a := M i) (j := j)
    hW.2.1.le hfgc).1
  have hlen := lists_length_le (Tm i) (bg i) (fg i) (transferY p) payV (M i) j
    fun ℓ => (hfg i ℓ).1
  refine ⟨hlen, by linarith [hfit.2.2.2.1, hfit.2.2.2.2.2.2],
    by linarith [hfit.2.2.2.2.2.1, hfit.2.2.2.2.2.2], hslack.1, hslack.2, hval, fun hpos => ?_⟩
  obtain ⟨q, hq, -, hq8⟩ := alignment_witness hk _ _ w hval hlen hpos
  exact ⟨q, hq, hq8⟩

end EdgePricing

/-! ## The witness cap and the backup switch (lines 625–638) -/

section WitnessCap

variable {k : ℕ}

/-- A recorded witness in one row: two pieces in distinct parents of equal reference length
`ref`, worth `val₁` and `val₂` to the buyer. -/
structure Witness where
  /-- The common reference length of the two pieces. -/
  ref : ℝ
  /-- The buyer's value of the first piece. -/
  val₁ : ℝ
  /-- The buyer's value of the second piece. -/
  val₂ : ℝ

/-- The absolute discrepancy of a witness. -/
def Witness.disc (Z : Witness) : ℝ := |Z.val₁ - Z.val₂|

/-- `D_i`, the largest absolute discrepancy among the recorded witnesses, or zero. -/
noncomputable def discCap (W : List Witness) : ℝ := (W.map Witness.disc).foldr max 0

theorem discCap_nonneg (W : List Witness) : 0 ≤ discCap W := by
  induction W with
  | nil => simp [discCap]
  | cons Z W ih =>
    simp only [discCap, List.map_cons, List.foldr_cons] at ih ⊢
    exact ih.trans (le_max_right _ _)

theorem le_discCap {W : List Witness} {Z : Witness} (h : Z ∈ W) : Z.disc ≤ discCap W := by
  induction W with
  | nil => simp at h
  | cons Z' W ih =>
    simp only [discCap, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem exists_of_lt_discCap {W : List Witness} {c : ℝ} (hc : 0 ≤ c) (h : c < discCap W) :
    ∃ Z ∈ W, c < Z.disc := by
  induction W with
  | nil => simp [discCap] at h; linarith
  | cons Z W ih =>
    simp only [discCap, List.map_cons, List.foldr_cons] at ih h
    rcases lt_max_iff.mp h with h1 | h1
    · exact ⟨Z, List.mem_cons_self .., h1⟩
    · obtain ⟨Z', hZ', h2⟩ := ih h1
      exact ⟨Z', List.mem_cons_of_mem _ hZ', h2⟩

/-- Two pieces of equal reference value whose values differ by more than `D` include one whose
value differs from its reference value by more than `D / 2`. -/
theorem split_of_disc {D : ℝ} (Z : Witness) (h : D < Z.disc) :
    D / 2 < |Z.val₁ - Z.ref| ∨ D / 2 < |Z.val₂ - Z.ref| := by
  by_contra hcon
  rw [not_or, not_lt, not_lt] at hcon
  have h1 := abs_sub_le Z.val₁ Z.ref Z.val₂
  rw [abs_sub_comm Z.ref Z.val₂] at h1
  unfold Witness.disc at h
  linarith

/-- **The size check** (lines 626–627). If `D_i > F N⁻⁶⁵⁰`, some recorded witness has a piece
whose value differs from its reference value by more than `F N⁻⁶⁵⁰ / 2 > F N⁻⁵⁰⁰⁰`, which gives
a measured split on `U`. -/
theorem discCap_split (hk : 2 ≤ k) {W : List Witness}
    (h : F_cap k * (N_slots k : ℝ)⁻¹ ^ 650 < discCap W) :
    (∃ Z ∈ W, F_cap k * (N_slots k : ℝ)⁻¹ ^ 650 / 2 < |Z.val₁ - Z.ref| ∨
        F_cap k * (N_slots k : ℝ)⁻¹ ^ 650 / 2 < |Z.val₂ - Z.ref|) ∧
      F_cap k * (N_slots k : ℝ)⁻¹ ^ 5000 < F_cap k * (N_slots k : ℝ)⁻¹ ^ 650 / 2 := by
  have h0 : 0 ≤ F_cap k * (N_slots k : ℝ)⁻¹ ^ 650 := by
    have := F_cap_pos hk; have := invN_pos hk; positivity
  obtain ⟨Z, hZ, hZd⟩ := exists_of_lt_discCap h0 h
  exact ⟨⟨Z, hZ, split_of_disc Z hZd⟩, half_gap_gen hk (by norm_num)⟩

/-- `K D ≤ F N⁻⁵⁰` whenever `0 ≤ D ≤ F N⁻⁶⁵⁰`. -/
theorem K_scale_mul_le_gen (hk : 2 ≤ k) {D : ℝ} {m n : ℕ} (hmn : n = 600 + m)
    (hD : D ≤ F_cap k * (N_slots k : ℝ)⁻¹ ^ n) :
    K_scale k * D ≤ F_cap k * (N_slots k : ℝ)⁻¹ ^ m := by
  have hK : 0 ≤ K_scale k := by unfold K_scale; have := N_cast_pos hk; positivity
  calc K_scale k * D ≤ K_scale k * (F_cap k * (N_slots k : ℝ)⁻¹ ^ n) :=
        mul_le_mul_of_nonneg_left hD hK
    _ = F_cap k * (K_scale k * (N_slots k : ℝ)⁻¹ ^ n) := by ring
    _ = F_cap k * (N_slots k : ℝ)⁻¹ ^ m := by rw [K_scale_mul_gen hk hmn]

/-- **The scaled cap fits** (line 627). If `D_i ≤ F N⁻⁶⁵⁰` then
`K D_i ≤ F N⁻⁵⁰ < F - F N⁻⁵⁰⁰⁰`, so `K D_i` fits in any stock parent. -/
theorem discCap_small (hk : 2 ≤ k) {W : List Witness}
    (h : discCap W ≤ F_cap k * (N_slots k : ℝ)⁻¹ ^ 650) :
    K_scale k * discCap W ≤ F_cap k * (N_slots k : ℝ)⁻¹ ^ 50 ∧
      F_cap k * (N_slots k : ℝ)⁻¹ ^ 50 < F_cap k - F_cap k * (N_slots k : ℝ)⁻¹ ^ 5000 :=
  ⟨K_scale_mul_le_gen hk (by norm_num) h, two_small_lt_F_gen hk (by norm_num) (by norm_num)⟩

/-- **The backup switch** (lines 633–636). Suppose the primary payment prefix `P_j` (worth
`pay j`) and its backup `B_j` (worth `vB`) both lie within `D` of the corresponding spare
prefix (worth `vS`). Switching payment `j` alone to its backup changes the departure label `j`
by `v(P_j) - v(B_j)` and the receiving label `j + 1` by `v(B_j) - v(P_j)`, leaves all other
labels unchanged, and changes every label by at most `2 D` and every comparison by at most
`4 D`. -/
theorem backup_switch (hk : 2 ≤ k) (base pay : Fin k → ℝ) (j : Fin k) {vB vS D : ℝ}
    (hP : |pay j - vS| ≤ D) (hB : |vB - vS| ≤ D) :
    payRow base (Function.update pay j vB) j - payRow base pay j = pay j - vB ∧
    payRow base (Function.update pay j vB) (nextL j) - payRow base pay (nextL j)
      = vB - pay j ∧
    (∀ ℓ, ℓ ≠ j → ℓ ≠ nextL j →
      payRow base (Function.update pay j vB) ℓ = payRow base pay ℓ) ∧
    |pay j - vB| ≤ 2 * D ∧
    (∀ ℓ, |payRow base (Function.update pay j vB) ℓ - payRow base pay ℓ| ≤ 2 * D) ∧
    (∀ ℓ ℓ', |(payRow base (Function.update pay j vB) ℓ
        - payRow base (Function.update pay j vB) ℓ')
        - (payRow base pay ℓ - payRow base pay ℓ')| ≤ 4 * D) := by
  have hpj := prevL_ne hk j
  have hnj := nextL_ne hk j
  have h1 : payRow base (Function.update pay j vB) j - payRow base pay j = pay j - vB := by
    unfold payRow
    rw [Function.update_of_ne hpj, Function.update_self]; ring
  have h2 : payRow base (Function.update pay j vB) (nextL j) - payRow base pay (nextL j)
      = vB - pay j := by
    unfold payRow
    rw [prevL_nextL, Function.update_self, Function.update_of_ne hnj]; ring
  have h3 : ∀ ℓ, ℓ ≠ j → ℓ ≠ nextL j →
      payRow base (Function.update pay j vB) ℓ = payRow base pay ℓ := by
    intro ℓ hℓj hℓn
    have hp : prevL ℓ ≠ j := fun h => hℓn ((prevL_eq_iff j ℓ).1 h)
    unfold payRow
    rw [Function.update_of_ne hp, Function.update_of_ne hℓj]
  have h4 : |pay j - vB| ≤ 2 * D := by
    have := abs_sub_le (pay j) vS vB
    rw [abs_sub_comm vS vB] at this
    linarith
  have h5 : ∀ ℓ, |payRow base (Function.update pay j vB) ℓ - payRow base pay ℓ| ≤ 2 * D := by
    intro ℓ
    by_cases hℓj : ℓ = j
    · rw [hℓj, h1]; exact h4
    by_cases hℓn : ℓ = nextL j
    · rw [hℓn, h2, abs_sub_comm]; exact h4
    rw [h3 ℓ hℓj hℓn, sub_self, abs_zero]
    exact (abs_nonneg _).trans h4
  refine ⟨h1, h2, h3, h4, h5, fun ℓ ℓ' => ?_⟩
  have e : (payRow base (Function.update pay j vB) ℓ
        - payRow base (Function.update pay j vB) ℓ')
        - (payRow base pay ℓ - payRow base pay ℓ')
      = (payRow base (Function.update pay j vB) ℓ - payRow base pay ℓ)
        - (payRow base (Function.update pay j vB) ℓ' - payRow base pay ℓ') := by ring
  rw [e]
  have := abs_sub (payRow base (Function.update pay j vB) ℓ - payRow base pay ℓ)
    (payRow base (Function.update pay j vB) ℓ' - payRow base pay ℓ')
  linarith [h5 ℓ, h5 ℓ']

/-- **The backup switch changes any shortfall by at most `4 D`** (line 636). -/
theorem backup_switch_shortfall (hk : 2 ≤ k) (base pay : Fin k → ℝ) (j : Fin k) {vB vS D : ℝ}
    (hP : |pay j - vS| ≤ D) (hB : |vB - vS| ≤ D) (O : Fin k → Prop) {m : Fin k} (hm : O m) :
    |(openMax O (payRow base (Function.update pay j vB))
        - payRow base (Function.update pay j vB) m)
      - (openMax O (payRow base pay) - payRow base pay m)| ≤ 4 * D := by
  have h5 := (backup_switch hk base pay j hP hB).2.2.2.2.1
  have hb : ∀ ℓ, payRow base (Function.update pay j vB) ℓ ≤ payRow base pay ℓ + 2 * D ∧
      payRow base pay ℓ ≤ payRow base (Function.update pay j vB) ℓ + 2 * D := fun ℓ => by
    have := abs_le.mp (h5 ℓ)
    constructor <;> linarith [this.1, this.2]
  have hu := openMax_le_add (O := O) ⟨m, hm⟩ fun ℓ _ => (hb ℓ).1
  have hl := openMax_le_add (O := O) ⟨m, hm⟩ fun ℓ _ => (hb ℓ).2
  have hm' := hb m
  rw [abs_le]
  constructor <;> linarith [hm'.1, hm'.2]

end WitnessCap

end LeanAlmostCubic.Section4.Currency
