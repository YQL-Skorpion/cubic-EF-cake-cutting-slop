import LeanCubic.Model
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi

/-!
# Section 2.2 Combinatorial and Analytical Lemmas (Log-Interval Avoidance & Balance Ratios)

This module formalizes the standalone combinatorial and analytical core of Section 2.2
("The transcript", pp. 2–4) of *Optimal Query Complexity of Exact Envy-Free Cake Cutting*,
together with the parameter inequalities required in Sections 2.3 and 2.4:

1. **Section 2.2 Parameters** (`k`, `Q`, `η`, `D`, `M`, `α`, `R`):
   backward-recursive transfer thresholds `α_g` and separation factors `R_g = D / α_{g+1}`.
2. **Log-interval avoidance** (Eqs. (3)–(5), pp. 3–4):
   disjointness of candidate intervals `[h_j / R_g, R_g * h_j]`, pigeonhole existence and unique
   first valid candidate `chooseTransfer`, cell-length bound `|J| ≤ 2 * h / α_g`, cardinality
   bound `|F| < M` on the distance set `distanceSet`, and ratio separation (`> R_g` within a
   group and `> D` across all transfers).
3. **Deterministic 5-least-queried buyer selection** (Eq. (2), p. 3):
   explicit deterministic sorting of eligible buyers by `(cnt i, i)` yielding `5` buyers whose
   total query count in the block is at most `k`.
4. **Cell-split balance-ratio step and induction** (Lemma 2.3 arithmetic core, p. 4):
   one-step balance-ratio preservation `≤ 4 * (a + η)` for both interior evaluation splits and
   signed inversion splits, plus the geometric-sum bound `ratioBound n t < 1 / 12 < 1 / 4`
   for all `t ≤ Q`.
-/

namespace LeanCubic.LowerBound

open scoped BigOperators

/-! ### 1. Section 2.2 Parameters (`k`, `Q`, `η`, `D`, `M`, `α`, `R`) -/

/-- Number of query blocks `k = ⌊n / 10⌋`. -/
def k (n : ℕ) : ℕ := n / 10

lemma one_le_k {n : ℕ} (hn : 10 ≤ n) : 1 ≤ k n := by
  unfold k; omega

lemma k_pos {n : ℕ} (hn : 10 ≤ n) : 0 < k n :=
  one_le_k hn

lemma ten_mul_k_le (n : ℕ) : 10 * k n ≤ n := by
  unfold k; omega

lemma six_mul_k_le_sub_four_mul_k (n : ℕ) : 6 * k n ≤ n - 4 * k n := by
  have h := ten_mul_k_le n
  omega

lemma six_le_sub_four_mul_k {n : ℕ} (hn : 10 ≤ n) : 6 ≤ n - 4 * k n := by
  have h1 := one_le_k hn
  have h2 := six_mul_k_le_sub_four_mul_k n
  omega

lemma two_mul_k_add_two_lt_six_mul_k {n : ℕ} (hn : 10 ≤ n) : 2 * k n + 2 < 6 * k n := by
  have h1 := one_le_k hn
  omega

lemma five_mul_k_le_sub_five_mul {n g : ℕ} (hg1 : 1 ≤ g) (hgk : g ≤ k n) :
    5 * k n ≤ n - 5 * (g - 1) := by
  have h := ten_mul_k_le n
  omega

/-- Total prefix-query budget `Q = k^3`. -/
def Q (n : ℕ) : ℕ := (k n) ^ 3

lemma Q_eq_k_mul_k_sq (n : ℕ) : Q n = k n * (k n) ^ 2 := by
  unfold Q; ring

lemma one_le_Q {n : ℕ} (hn : 10 ≤ n) : 1 ≤ Q n := by
  unfold Q
  exact Nat.one_le_pow 3 (k n) (one_le_k hn)

lemma Q_pos {n : ℕ} (hn : 10 ≤ n) : 0 < Q n :=
  one_le_Q hn

/-- Relative transfer cap `η = 4^{-(Q + 2)}`. -/
noncomputable def η (n : ℕ) : ℝ := 1 / (4 : ℝ) ^ (Q n + 2)

lemma η_eq_zpow (n : ℕ) : η n = (4 : ℝ) ^ (- ((Q n + 2 : ℕ) : ℤ)) := by
  unfold η
  rw [zpow_neg, zpow_natCast, one_div]

lemma η_pos (n : ℕ) : 0 < η n := by
  unfold η
  positivity

lemma η_le_one_div_64 {n : ℕ} (hn : 10 ≤ n) : η n ≤ 1 / 64 := by
  unfold η
  have hQ : 3 ≤ Q n + 2 := by
    have := one_le_Q hn
    omega
  have hpow : (64 : ℝ) ≤ (4 : ℝ) ^ (Q n + 2) := by
    have h64 : (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h64]
    exact pow_le_pow_right₀ (by norm_num) hQ
  exact one_div_le_one_div_of_le (by norm_num) hpow

lemma η_lt_one (n : ℕ) : η n < 1 := by
  unfold η
  have hpow : (1 : ℝ) < (4 : ℝ) ^ (Q n + 2) := by
    have h2 : Q n + 2 ≠ 0 := by omega
    exact one_lt_pow₀ (by norm_num) h2
  exact div_lt_one (by linarith) |>.mpr hpow

lemma four_pow_Q_add_one_mul_η_div_three (n : ℕ) :
    (4 : ℝ) ^ (Q n + 1) * η n / 3 = 1 / 12 := by
  unfold η
  have hpow : (4 : ℝ) ^ (Q n + 2) = (4 : ℝ) ^ (Q n + 1) * 4 := by
    rw [pow_succ]
  have hne : (4 : ℝ) ^ (Q n + 1) ≠ 0 := by positivity
  rw [hpow]
  field_simp [hne]
  norm_num

/-- Global transfer separation factor `D = 100 * n * (Q + 1)`. -/
def D (n : ℕ) : ℝ := ((100 * n * (Q n + 1) : ℕ) : ℝ)

lemma D_eq (n : ℕ) : D n = 100 * (n : ℝ) * ((Q n : ℝ) + 1) := by
  unfold D
  push_cast
  ring

lemma three_lt_D {n : ℕ} (hn : 10 ≤ n) : 3 < D n := by
  have h1 : 1000 ≤ 100 * n := by omega
  have h2 : 1 ≤ Q n + 1 := by omega
  have h3 : 1000 ≤ 100 * n * (Q n + 1) := le_trans h1 (Nat.le_mul_of_pos_right _ h2)
  have hnat : 3 < 100 * n * (Q n + 1) := by omega
  unfold D
  exact_mod_cast hnat

lemma one_lt_D {n : ℕ} (hn : 10 ≤ n) : 1 < D n :=
  lt_trans (by norm_num) (three_lt_D hn)

lemma D_pos {n : ℕ} (hn : 10 ≤ n) : 0 < D n :=
  lt_trans (by norm_num) (three_lt_D hn)

lemma four_mul_n_mul_Q_div_D_lt_half {n : ℕ} (hn : 10 ≤ n) :
    4 * (n : ℝ) * (Q n : ℝ) / D n < 1 / 2 := by
  have hDpos : 0 < D n := D_pos hn
  rw [div_lt_iff₀ hDpos, D_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hQ_nn : (0 : ℝ) ≤ (Q n : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma two_mul_Q_div_D_lt_one {n : ℕ} (hn : 10 ≤ n) :
    2 * (Q n : ℝ) / D n < 1 := by
  have hDpos : 0 < D n := D_pos hn
  rw [div_lt_iff₀ hDpos, D_eq]
  have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hQ_nn : (0 : ℝ) ≤ (Q n : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Number of candidate transfer scales `M = (2^{Q + 1} + 1) * 3^Q + 1`. -/
def M (n : ℕ) : ℕ := (2 ^ (Q n + 1) + 1) * 3 ^ Q n + 1

lemma one_le_M (n : ℕ) : 1 ≤ M n := by
  unfold M; omega

lemma M_pos (n : ℕ) : 0 < M n :=
  one_le_M n

/-- Auxiliary downward step for `α`, indexed by `d = (k n + 1) - g`. -/
noncomputable def αAux (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | d + 1 => η n / (D n / αAux n d) ^ (3 * M n)

private lemma αAux_pos_and_le_one {n : ℕ} (hn : 10 ≤ n) :
    ∀ d : ℕ, 0 < αAux n d ∧ αAux n d ≤ 1
  | 0 => ⟨by simp [αAux], by simp [αAux]⟩
  | d + 1 => by
      obtain ⟨hpos, hle⟩ := αAux_pos_and_le_one hn d
      have hD : 3 < D n := three_lt_D hn
      have hDle : D n ≤ D n / αAux n d := by
        rw [le_div_iff₀ hpos]
        nlinarith
      have hr1 : 1 < D n / αAux n d := by linarith
      have hexp : 3 * M n ≠ 0 := by
        have := one_le_M n
        omega
      have hpow1 : 1 < (D n / αAux n d) ^ (3 * M n) :=
        one_lt_pow₀ hr1 hexp
      have hηpos : 0 < η n := η_pos n
      have hηlt : η n < 1 := η_lt_one n
      have hnext_pos : 0 < η n / (D n / αAux n d) ^ (3 * M n) :=
        div_pos hηpos (by linarith)
      have hnext_lt : η n / (D n / αAux n d) ^ (3 * M n) < η n :=
        div_lt_self hηpos hpow1
      exact ⟨hnext_pos, by simp only [αAux]; linarith⟩

/-- Lower-ratio parameter `α_g` for group `g` (`1 ≤ g ≤ k + 1`), defined by backward recursion
from `α_{k + 1} = 1`. -/
noncomputable def α (n g : ℕ) : ℝ :=
  αAux n (k n + 1 - g)

/-- Group-`g` log-interval avoidance factor `R_g = D / α_{g + 1}`. -/
noncomputable def R (n g : ℕ) : ℝ :=
  D n / α n (g + 1)

@[simp]
lemma α_k_add_one (n : ℕ) : α n (k n + 1) = 1 := by
  unfold α
  rw [Nat.sub_self]
  rfl

lemma R_eq (n g : ℕ) : R n g = D n / α n (g + 1) := rfl

lemma α_eq_div {n g : ℕ} (hgk : g ≤ k n) :
    α n g = η n / (R n g) ^ (3 * M n) := by
  have hsub1 : k n + 1 - g = (k n - g) + 1 := by omega
  have hsub2 : k n + 1 - (g + 1) = k n - g := by omega
  simp only [α, R, hsub1, hsub2, αAux]

lemma α_eq_zpow {n g : ℕ} (hgk : g ≤ k n) :
    α n g = η n * (R n g) ^ (- ((3 * M n : ℕ) : ℤ)) := by
  rw [α_eq_div hgk, zpow_neg, zpow_natCast, div_eq_mul_inv]

lemma α_pos {n : ℕ} (hn : 10 ≤ n) (g : ℕ) : 0 < α n g :=
  (αAux_pos_and_le_one hn (k n + 1 - g)).1

lemma α_le_one {n : ℕ} (hn : 10 ≤ n) (g : ℕ) : α n g ≤ 1 :=
  (αAux_pos_and_le_one hn (k n + 1 - g)).2

lemma α_succ_pos {n : ℕ} (hn : 10 ≤ n) (g : ℕ) : 0 < α n (g + 1) :=
  α_pos hn (g + 1)

lemma α_succ_le_one {n : ℕ} (hn : 10 ≤ n) (g : ℕ) : α n (g + 1) ≤ 1 :=
  α_le_one hn (g + 1)

lemma D_le_R {n : ℕ} (hn : 10 ≤ n) (g : ℕ) : D n ≤ R n g := by
  unfold R
  have hαpos : 0 < α n (g + 1) := α_succ_pos hn g
  have hαle : α n (g + 1) ≤ 1 := α_succ_le_one hn g
  have hDpos : 0 < D n := D_pos hn
  rw [le_div_iff₀ hαpos]
  nlinarith

lemma three_lt_R {n : ℕ} (hn : 10 ≤ n) (g : ℕ) : 3 < R n g :=
  lt_of_lt_of_le (three_lt_D hn) (D_le_R hn g)

lemma one_lt_R {n : ℕ} (hn : 10 ≤ n) (g : ℕ) : 1 < R n g :=
  lt_trans (by norm_num) (three_lt_R hn g)

lemma R_pos {n : ℕ} (hn : 10 ≤ n) (g : ℕ) : 0 < R n g :=
  lt_trans (by norm_num) (one_lt_R hn g)

lemma α_lt_η {n g : ℕ} (hn : 10 ≤ n) (hgk : g ≤ k n) : α n g < η n := by
  rw [α_eq_div hgk]
  have hR1 : 1 < R n g := one_lt_R hn g
  have hexp : 3 * M n ≠ 0 := by
    have := one_le_M n
    omega
  exact div_lt_self (η_pos n) (one_lt_pow₀ hR1 hexp)

lemma R_mul_α_succ {n : ℕ} (hn : 10 ≤ n) (g : ℕ) :
    R n g * α n (g + 1) = D n := by
  unfold R
  exact div_mul_cancel₀ (D n) (ne_of_gt (α_succ_pos hn g))

/-! ### 2. Choosing a Transfer (Log-Interval Avoidance, Eqs. (3)–(5)) -/

/-- Candidate transfer amount `h_j = η * s / R_g^{3j}` for `j ∈ {1, ..., M}`. -/
noncomputable def cand (n g : ℕ) (s : ℝ) (j : ℕ) : ℝ :=
  η n * s / (R n g) ^ (3 * j)

lemma cand_pos {n : ℕ} (hn : 10 ≤ n) (g : ℕ) {s : ℝ} (hs : 0 < s) (j : ℕ) :
    0 < cand n g s j := by
  unfold cand
  have hη : 0 < η n := η_pos n
  have hR : 0 < R n g := R_pos hn g
  positivity

lemma α_mul_le_cand {n g : ℕ} (hn : 10 ≤ n) (hgk : g ≤ k n)
    {s : ℝ} (hs : 0 ≤ s) {j : ℕ} (hj : j ≤ M n) :
    α n g * s ≤ cand n g s j := by
  unfold cand
  rw [α_eq_div hgk, div_mul_eq_mul_div]
  have hR1 : 1 ≤ R n g := le_of_lt (one_lt_R hn g)
  have hRpos : 0 < (R n g) ^ (3 * j) := pow_pos (R_pos hn g) (3 * j)
  have hpow : (R n g) ^ (3 * j) ≤ (R n g) ^ (3 * M n) :=
    pow_le_pow_right₀ hR1 (by omega)
  have hnum : 0 ≤ η n * s := mul_nonneg (le_of_lt (η_pos n)) hs
  exact div_le_div_of_nonneg_left hnum hRpos hpow

lemma cand_lt_η_mul {n : ℕ} (hn : 10 ≤ n) (g : ℕ)
    {s : ℝ} (hs : 0 < s) {j : ℕ} (hj : 1 ≤ j) :
    cand n g s j < η n * s := by
  unfold cand
  have hnum : 0 < η n * s := mul_pos (η_pos n) hs
  have hpow1 : 1 < (R n g) ^ (3 * j) :=
    one_lt_pow₀ (one_lt_R hn g) (by omega)
  exact div_lt_self hnum hpow1

lemma cand_bounds {n g : ℕ} (hn : 10 ≤ n) (hgk : g ≤ k n)
    {s : ℝ} (hs : 0 < s) {j : ℕ} (hj : j ∈ Finset.Icc 1 (M n)) :
    α n g * s ≤ cand n g s j ∧ cand n g s j < η n * s := by
  rw [Finset.mem_Icc] at hj
  exact ⟨α_mul_le_cand hn hgk (le_of_lt hs) hj.2, cand_lt_η_mul hn g hs hj.1⟩

/-- For `j₁ < j₂`, the upper endpoint `R_g * cand j₂` lies strictly below the lower endpoint
`cand j₁ / R_g`. -/
lemma R_mul_cand_lt_cand_div_R {n : ℕ} (hn : 10 ≤ n) (g : ℕ)
    {s : ℝ} (hs : 0 < s) {j₁ j₂ : ℕ} (hj : j₁ < j₂) :
    R n g * cand n g s j₂ < cand n g s j₁ / R n g := by
  unfold cand
  have hR1 : 1 < R n g := one_lt_R hn g
  have hRpos : 0 < R n g := R_pos hn g
  have hRne : R n g ≠ 0 := ne_of_gt hRpos
  have hnum : 0 < η n * s := mul_pos (η_pos n) hs
  have hj₂_split : 3 * j₂ = (3 * j₂ - 1) + 1 := by omega
  have hleft : R n g * (η n * s / (R n g) ^ (3 * j₂)) = η n * s / (R n g) ^ (3 * j₂ - 1) := by
    nth_rw 1 [hj₂_split]
    rw [pow_succ, ← div_div, mul_div_cancel₀ _ hRne]
  have hright : η n * s / (R n g) ^ (3 * j₁) / R n g = η n * s / (R n g) ^ (3 * j₁ + 1) := by
    rw [div_div, ← pow_succ]
  rw [hleft, hright]
  have hexp : 3 * j₁ + 1 < 3 * j₂ - 1 := by omega
  have hpow_lt : (R n g) ^ (3 * j₁ + 1) < (R n g) ^ (3 * j₂ - 1) :=
    pow_lt_pow_right₀ hR1 hexp
  exact div_lt_div_of_pos_left hnum (pow_pos hRpos _) hpow_lt

/-- For `j₁ < j₂`, the closed avoidance intervals `[cand j₁ / R_g, R_g * cand j₁]` and
`[cand j₂ / R_g, R_g * cand j₂]` are disjoint. -/
lemma disjoint_cand_Icc_of_lt {n : ℕ} (hn : 10 ≤ n) (g : ℕ)
    {s : ℝ} (hs : 0 < s) {j₁ j₂ : ℕ} (hj : j₁ < j₂) :
    Disjoint
      (Set.Icc (cand n g s j₁ / R n g) (R n g * cand n g s j₁))
      (Set.Icc (cand n g s j₂ / R n g) (R n g * cand n g s j₂)) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hlt := R_mul_cand_lt_cand_div_R hn g hs hj
  linarith [hx₁.1, hx₂.2]

lemma disjoint_cand_Icc_of_ne {n : ℕ} (hn : 10 ≤ n) (g : ℕ)
    {s : ℝ} (hs : 0 < s) {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    Disjoint
      (Set.Icc (cand n g s j₁ / R n g) (R n g * cand n g s j₁))
      (Set.Icc (cand n g s j₂ / R n g) (R n g * cand n g s j₂)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact disjoint_cand_Icc_of_lt hn g hs hlt
  · exact (disjoint_cand_Icc_of_lt hn g hs hgt).symm

/-- Pigeonhole existence of a valid candidate index `j ∈ {1, ..., M}` whose log-interval
`[cand j / R_g, R_g * cand j]` avoids `F`, whenever `F.card < M`. -/
lemma exists_valid_cand {n : ℕ} (hn : 10 ≤ n) (g : ℕ)
    {s : ℝ} (hs : 0 < s) {F : Finset ℝ} (hF : F.card < M n) :
    ∃ j, j ∈ Finset.Icc 1 (M n) ∧
      ∀ f ∈ F, f ∉ Set.Icc (cand n g s j / R n g) (R n g * cand n g s j) := by
  classical
  by_contra hno
  push Not at hno
  let φ : ℕ → ℝ := fun j =>
    if hj : j ∈ Finset.Icc 1 (M n) then (hno j hj).choose else 0
  have hφ_mem : ∀ j ∈ Finset.Icc 1 (M n), φ j ∈ F := by
    intro j hj
    simp only [φ, hj, ↓reduceDIte]
    exact (hno j hj).choose_spec.1
  have hφ_Icc : ∀ j ∈ Finset.Icc 1 (M n),
      φ j ∈ Set.Icc (cand n g s j / R n g) (R n g * cand n g s j) := by
    intro j hj
    simp only [φ, hj, ↓reduceDIte]
    exact (hno j hj).choose_spec.2
  have hinj : Set.InjOn φ (Finset.Icc 1 (M n)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    by_contra hne
    have hdisj := disjoint_cand_Icc_of_ne hn g hs hne
    have hm₁ := hφ_Icc j₁ hj₁
    have hm₂ := heq ▸ hφ_Icc j₂ hj₂
    exact Set.disjoint_left.mp hdisj hm₁ hm₂
  have hcard : (Finset.Icc 1 (M n)).card ≤ F.card :=
    Finset.card_le_card_of_injOn φ hφ_mem hinj
  rw [Nat.card_Icc] at hcard
  omega

/-- Index `j ∈ {1, ..., M}` of the first candidate avoiding `F`. -/
noncomputable def chooseTransferIdx (n g : ℕ) (s : ℝ) (F : Finset ℝ) : ℕ :=
  open scoped Classical in
  if h : ∃ j, j ∈ Finset.Icc 1 (M n) ∧
      ∀ f ∈ F, f ∉ Set.Icc (cand n g s j / R n g) (R n g * cand n g s j)
  then Nat.find h
  else 1

/-- First valid transfer amount `h = cand n g s j` avoiding `F` (Eq. (4)). -/
noncomputable def chooseTransfer (n g : ℕ) (s : ℝ) (F : Finset ℝ) : ℝ :=
  cand n g s (chooseTransferIdx n g s F)

lemma chooseTransferIdx_spec {n : ℕ} (hn : 10 ≤ n) (g : ℕ)
    {s : ℝ} (hs : 0 < s) {F : Finset ℝ} (hF : F.card < M n) :
    chooseTransferIdx n g s F ∈ Finset.Icc 1 (M n) ∧
    ∀ f ∈ F, f ∉ Set.Icc
      (cand n g s (chooseTransferIdx n g s F) / R n g)
      (R n g * cand n g s (chooseTransferIdx n g s F)) := by
  classical
  have hex := exists_valid_cand hn g hs hF
  have heq : chooseTransferIdx n g s F = Nat.find hex := by
    simp only [chooseTransferIdx, hex, ↓reduceDIte]
  rw [heq]
  exact Nat.find_spec hex

lemma chooseTransferIdx_min {n : ℕ} (hn : 10 ≤ n) (g : ℕ)
    {s : ℝ} (hs : 0 < s) {F : Finset ℝ} (hF : F.card < M n)
    {j' : ℕ} (hj' : j' ∈ Finset.Icc 1 (M n))
    (havoid : ∀ f ∈ F, f ∉ Set.Icc (cand n g s j' / R n g) (R n g * cand n g s j')) :
    chooseTransferIdx n g s F ≤ j' := by
  classical
  have hex := exists_valid_cand hn g hs hF
  have heq : chooseTransferIdx n g s F = Nat.find hex := by
    simp only [chooseTransferIdx, hex, ↓reduceDIte]
  rw [heq]
  exact Nat.find_min' hex ⟨hj', havoid⟩

/-- There exists a unique smallest `j ∈ Finset.Icc 1 (M n)` whose candidate interval avoids `F`,
witnessed by `chooseTransferIdx n g s F`. -/
lemma existsUnique_smallest_valid_cand {n : ℕ} (hn : 10 ≤ n) (g : ℕ)
    {s : ℝ} (hs : 0 < s) {F : Finset ℝ} (hF : F.card < M n) :
    ∃! j : ℕ,
      (j ∈ Finset.Icc 1 (M n) ∧
        ∀ f ∈ F, f ∉ Set.Icc (cand n g s j / R n g) (R n g * cand n g s j)) ∧
      ∀ j' ∈ Finset.Icc 1 (M n),
        (∀ f ∈ F, f ∉ Set.Icc (cand n g s j' / R n g) (R n g * cand n g s j')) → j ≤ j' := by
  refine ⟨chooseTransferIdx n g s F,
    ⟨chooseTransferIdx_spec hn g hs hF, fun j' hj' hav => chooseTransferIdx_min hn g hs hF hj' hav⟩,
    ?_⟩
  rintro j ⟨⟨hj_mem, hj_av⟩, hj_min⟩
  have h1 : chooseTransferIdx n g s F ≤ j :=
    chooseTransferIdx_min hn g hs hF hj_mem hj_av
  have h2 : j ≤ chooseTransferIdx n g s F :=
    hj_min _ (chooseTransferIdx_spec hn g hs hF).1 (chooseTransferIdx_spec hn g hs hF).2
  omega

lemma chooseTransfer_pos {n : ℕ} (hn : 10 ≤ n) (g : ℕ)
    {s : ℝ} (hs : 0 < s) (F : Finset ℝ) :
    0 < chooseTransfer n g s F :=
  cand_pos hn g hs (chooseTransferIdx n g s F)

lemma α_mul_le_chooseTransfer {n g : ℕ} (hn : 10 ≤ n) (hgk : g ≤ k n)
    {s : ℝ} (hs : 0 < s) {F : Finset ℝ} (hF : F.card < M n) :
    α n g * s ≤ chooseTransfer n g s F := by
  unfold chooseTransfer
  exact (cand_bounds hn hgk hs (chooseTransferIdx_spec hn g hs hF).1).1

lemma chooseTransfer_lt_η_mul {n : ℕ} (hn : 10 ≤ n) (g : ℕ)
    {s : ℝ} (hs : 0 < s) {F : Finset ℝ} (hF : F.card < M n) :
    chooseTransfer n g s F < η n * s := by
  unfold chooseTransfer
  have hj := (chooseTransferIdx_spec hn g hs hF).1
  rw [Finset.mem_Icc] at hj
  exact cand_lt_η_mul hn g hs hj.1

lemma chooseTransfer_notMem_Icc {n : ℕ} (hn : 10 ≤ n) (g : ℕ)
    {s : ℝ} (hs : 0 < s) {F : Finset ℝ} (hF : F.card < M n) :
    ∀ f ∈ F, f ∉ Set.Icc
      (chooseTransfer n g s F / R n g)
      (R n g * chooseTransfer n g s F) := by
  unfold chooseTransfer
  exact (chooseTransferIdx_spec hn g hs hF).2

lemma chooseTransfer_avoid {n : ℕ} (hn : 10 ≤ n) (g : ℕ)
    {s : ℝ} (hs : 0 < s) {F : Finset ℝ} (hF : F.card < M n) :
    ∀ f ∈ F, f < chooseTransfer n g s F / R n g ∨ R n g * chooseTransfer n g s F < f := by
  intro f hf
  have hnot := chooseTransfer_notMem_Icc hn g hs hF f hf
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  exact hnot

/-- Eq. (3) cell-length bound: if `lenJ ≤ (1 + η) * s` and `0 ≤ s`, then `lenJ ≤ 2 * s`. -/
lemma cell_len_le_two_mul_s (n : ℕ) {s lenJ : ℝ} (hs : 0 ≤ s)
    (hJ : lenJ ≤ (1 + η n) * s) :
    lenJ ≤ 2 * s := by
  have hη : η n < 1 := η_lt_one n
  nlinarith

/-- Eq. (3) with `|J|` notation. -/
lemma abs_le_two_mul_s (n : ℕ) {s J : ℝ} (hs : 0 ≤ s)
    (hJ : |J| ≤ (1 + η n) * s) :
    |J| ≤ 2 * s :=
  cell_len_le_two_mul_s n hs hJ

/-- Eq. (5) cell-length bound in terms of `h = chooseTransfer n g s F`:
if `lenJ ≤ (1 + η) * s`, then `lenJ ≤ 2 * h / α_g`. -/
lemma cell_len_le_two_mul_chooseTransfer_div_α {n g : ℕ} (hn : 10 ≤ n) (hgk : g ≤ k n)
    {s lenJ : ℝ} (hs : 0 < s) {F : Finset ℝ} (hF : F.card < M n)
    (hJ : lenJ ≤ (1 + η n) * s) :
    lenJ ≤ 2 * chooseTransfer n g s F / α n g := by
  have h2s : lenJ ≤ 2 * s := cell_len_le_two_mul_s n (le_of_lt hs) hJ
  have hαs : α n g * s ≤ chooseTransfer n g s F :=
    α_mul_le_chooseTransfer hn hgk hs hF
  have hαpos : 0 < α n g := α_pos hn g
  have hs_le : s ≤ chooseTransfer n g s F / α n g := by
    rw [le_div_iff₀ hαpos]
    linarith
  calc lenJ ≤ 2 * s := h2s
    _ ≤ 2 * (chooseTransfer n g s F / α n g) := by linarith
    _ = 2 * chooseTransfer n g s F / α n g := (mul_div_assoc _ _ _).symm

/-- Eq. (5) with `|J|` notation. -/
lemma abs_le_two_mul_chooseTransfer_div_α {n g : ℕ} (hn : 10 ≤ n) (hgk : g ≤ k n)
    {s J : ℝ} (hs : 0 < s) {F : Finset ℝ} (hF : F.card < M n)
    (hJ : |J| ≤ (1 + η n) * s) :
    |J| ≤ 2 * chooseTransfer n g s F / α n g :=
  cell_len_le_two_mul_chooseTransfer_div_α hn hgk hs hF hJ

/-! #### Distance set `F` and transfer ratio separation -/

/-- The finite set `F` of distances `|y - ∑_r c_r * hs[r]|` for `y ∈ X_P ∪ {0}` and
coefficients `c : Fin hs.length → Fin 3` (representing `{0, 1, 2}`). -/
noncomputable def distanceSet (X_P : Finset ℝ) (hs : List ℝ) : Finset ℝ :=
  open scoped Classical in
  ((insert (0 : ℝ) X_P) ×ˢ (Finset.univ : Finset (Fin hs.length → Fin 3))).image
    (fun p => |p.1 - ∑ r : Fin hs.length, ((p.2 r : ℕ) : ℝ) * hs[r]|)

lemma mem_distanceSet {X_P : Finset ℝ} {hs : List ℝ} {z : ℝ} :
    z ∈ distanceSet X_P hs ↔
      ∃ y ∈ insert (0 : ℝ) X_P, ∃ c : Fin hs.length → Fin 3,
        z = |y - ∑ r : Fin hs.length, ((c r : ℕ) : ℝ) * hs[r]| := by
  classical
  simp only [distanceSet, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
    Prod.exists]
  constructor
  · rintro ⟨y, c, hy, rfl⟩
    exact ⟨y, hy, c, rfl⟩
  · rintro ⟨y, hy, c, rfl⟩
    exact ⟨y, c, hy, rfl⟩

lemma abs_sub_sum_mem_distanceSet {X_P : Finset ℝ} {hs : List ℝ}
    {y : ℝ} (hy : y ∈ insert (0 : ℝ) X_P) (c : Fin hs.length → Fin 3) :
    |y - ∑ r : Fin hs.length, ((c r : ℕ) : ℝ) * hs[r]| ∈ distanceSet X_P hs :=
  mem_distanceSet.mpr ⟨y, hy, c, rfl⟩

lemma abs_sub_sum_nat_mem_distanceSet {X_P : Finset ℝ} {hs : List ℝ}
    {y : ℝ} (hy : y ∈ insert (0 : ℝ) X_P)
    (c : Fin hs.length → ℕ) (hc : ∀ r, c r ≤ 2) :
    |y - ∑ r : Fin hs.length, (c r : ℝ) * hs[r]| ∈ distanceSet X_P hs := by
  let c' : Fin hs.length → Fin 3 := fun r => ⟨c r, by have := hc r; omega⟩
  have hsum : (∑ r : Fin hs.length, (c r : ℝ) * hs[r]) =
      ∑ r : Fin hs.length, ((c' r : ℕ) : ℝ) * hs[r] := rfl
  rw [hsum]
  exact abs_sub_sum_mem_distanceSet hy c'

/-- Cardinality bound `|F| < M` whenever `|X_P| ≤ 2^{Q + 1}` and `hs.length ≤ Q`. -/
lemma distanceSet_card_lt_M {n : ℕ} {X_P : Finset ℝ} {hs : List ℝ}
    (hX : X_P.card ≤ 2 ^ (Q n + 1)) (hhs : hs.length ≤ Q n) :
    (distanceSet X_P hs).card < M n := by
  classical
  unfold distanceSet M
  have himg :
      (((insert (0 : ℝ) X_P) ×ˢ (Finset.univ : Finset (Fin hs.length → Fin 3))).image
        (fun p => |p.1 - ∑ r : Fin hs.length, ((p.2 r : ℕ) : ℝ) * hs[r]|)).card ≤
      ((insert (0 : ℝ) X_P) ×ˢ (Finset.univ : Finset (Fin hs.length → Fin 3))).card :=
    Finset.card_image_le
  rw [Finset.card_product] at himg
  have hins : (insert (0 : ℝ) X_P).card ≤ 2 ^ (Q n + 1) + 1 :=
    le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right hX 1)
  have hfun : (Finset.univ : Finset (Fin hs.length → Fin 3)).card = 3 ^ hs.length := by
    simp [Finset.card_univ, Fintype.card_pi]
  rw [hfun] at himg
  have hpow : 3 ^ hs.length ≤ 3 ^ Q n :=
    Nat.pow_le_pow_right (by decide) hhs
  have hmul : (insert (0 : ℝ) X_P).card * 3 ^ hs.length ≤ (2 ^ (Q n + 1) + 1) * 3 ^ Q n :=
    Nat.mul_le_mul hins hpow
  omega

/-- Every earlier transfer amount `h' ∈ hs` has `|h'| ∈ distanceSet X_P hs` (by choosing `y = 0`
and a single coefficient `1`). -/
lemma abs_mem_distanceSet_of_mem (X_P : Finset ℝ) {hs : List ℝ} {h' : ℝ} (hh' : h' ∈ hs) :
    |h'| ∈ distanceSet X_P hs := by
  obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hh'
  let r₀ : Fin hs.length := ⟨idx, hlt⟩
  let c : Fin hs.length → Fin 3 := fun r => if r = r₀ then 1 else 0
  have hy : (0 : ℝ) ∈ insert (0 : ℝ) X_P := Finset.mem_insert_self 0 X_P
  rw [mem_distanceSet]
  refine ⟨0, hy, c, ?_⟩
  have hsum : (∑ r : Fin hs.length, ((c r : ℕ) : ℝ) * hs[r]) = hs[idx] := by
    rw [Finset.sum_eq_single r₀]
    · simp [c, r₀]
    · intro r _ hr
      simp [c, hr]
    · intro hr₀
      exact False.elim (hr₀ (Finset.mem_univ r₀))
  rw [hsum, zero_sub, abs_neg]

lemma mem_distanceSet_of_mem_of_nonneg (X_P : Finset ℝ) {hs : List ℝ} {h' : ℝ}
    (hh' : h' ∈ hs) (hnn : 0 ≤ h') :
    h' ∈ distanceSet X_P hs := by
  have habs := abs_mem_distanceSet_of_mem X_P hh'
  rwa [abs_of_nonneg hnn] at habs

/-- Abstract ratio separation against any positive `h' ∈ F`: if `h = chooseTransfer n g s F`
with `F.card < M`, then `h / h' > R_g` or `h' / h > R_g`. -/
lemma chooseTransfer_ratio_gt_R {n : ℕ} (hn : 10 ≤ n) (g : ℕ)
    {s : ℝ} (hs : 0 < s) {F : Finset ℝ} (hF : F.card < M n)
    {h' : ℝ} (hh'F : h' ∈ F) (hh'pos : 0 < h') :
    R n g < chooseTransfer n g s F / h' ∨ R n g < h' / chooseTransfer n g s F := by
  have hhpos : 0 < chooseTransfer n g s F := chooseTransfer_pos hn g hs F
  have hRpos : 0 < R n g := R_pos hn g
  rcases chooseTransfer_avoid hn g hs hF h' hh'F with hlt | hgt
  · left
    rw [lt_div_iff₀ hRpos] at hlt
    rw [lt_div_iff₀ hh'pos]
    linarith
  · right
    rwa [lt_div_iff₀ hhpos]

/-- Abstract ratio separation against `D`: for any positive `h' ∈ F`,
`h / h' > D` or `h' / h > D`. -/
lemma chooseTransfer_ratio_gt_D {n : ℕ} (hn : 10 ≤ n) (g : ℕ)
    {s : ℝ} (hs : 0 < s) {F : Finset ℝ} (hF : F.card < M n)
    {h' : ℝ} (hh'F : h' ∈ F) (hh'pos : 0 < h') :
    D n < chooseTransfer n g s F / h' ∨ D n < h' / chooseTransfer n g s F := by
  have hDR : D n ≤ R n g := D_le_R hn g
  rcases chooseTransfer_ratio_gt_R hn g hs hF hh'F hh'pos with h1 | h2
  · exact Or.inl (lt_of_le_of_lt hDR h1)
  · exact Or.inr (lt_of_le_of_lt hDR h2)

/-- Group-`g` transfer separation: if `h = chooseTransfer n g s (distanceSet X_P hs)` and
`h' ∈ hs` is any earlier positive transfer (in particular, any earlier transfer in group `g`),
then `h / h' > R_g` or `h' / h > R_g` (equivalently `max (h / h') (h' / h) > R_g`). -/
lemma earlier_transfer_ratio_gt_R {n : ℕ} (hn : 10 ≤ n) (g : ℕ)
    {s : ℝ} (hs_pos : 0 < s) {X_P : Finset ℝ} {hs : List ℝ}
    (hX : X_P.card ≤ 2 ^ (Q n + 1)) (hhs : hs.length ≤ Q n)
    {h' : ℝ} (hh' : h' ∈ hs) (hh'pos : 0 < h') :
    R n g < chooseTransfer n g s (distanceSet X_P hs) / h' ∨
      R n g < h' / chooseTransfer n g s (distanceSet X_P hs) := by
  have hcard : (distanceSet X_P hs).card < M n := distanceSet_card_lt_M hX hhs
  have hmem : h' ∈ distanceSet X_P hs :=
    mem_distanceSet_of_mem_of_nonneg X_P hh' (le_of_lt hh'pos)
  exact chooseTransfer_ratio_gt_R hn g hs_pos hcard hmem hh'pos

lemma earlier_transfer_max_ratio_gt_R {n : ℕ} (hn : 10 ≤ n) (g : ℕ)
    {s : ℝ} (hs_pos : 0 < s) {X_P : Finset ℝ} {hs : List ℝ}
    (hX : X_P.card ≤ 2 ^ (Q n + 1)) (hhs : hs.length ≤ Q n)
    {h' : ℝ} (hh' : h' ∈ hs) (hh'pos : 0 < h') :
    R n g < max
      (chooseTransfer n g s (distanceSet X_P hs) / h')
      (h' / chooseTransfer n g s (distanceSet X_P hs)) :=
  lt_max_iff.mpr (earlier_transfer_ratio_gt_R hn g hs_pos hX hhs hh' hh'pos)

/-- Global transfer separation across any groups: if `h = chooseTransfer n g s (distanceSet X_P hs)`
and `h' ∈ hs` is any earlier positive transfer in the run, then `h / h' > D` or `h' / h > D`
(equivalently `max (h / h') (h' / h) > D`). -/
lemma earlier_transfer_ratio_gt_D {n : ℕ} (hn : 10 ≤ n) (g : ℕ)
    {s : ℝ} (hs_pos : 0 < s) {X_P : Finset ℝ} {hs : List ℝ}
    (hX : X_P.card ≤ 2 ^ (Q n + 1)) (hhs : hs.length ≤ Q n)
    {h' : ℝ} (hh' : h' ∈ hs) (hh'pos : 0 < h') :
    D n < chooseTransfer n g s (distanceSet X_P hs) / h' ∨
      D n < h' / chooseTransfer n g s (distanceSet X_P hs) := by
  have hcard : (distanceSet X_P hs).card < M n := distanceSet_card_lt_M hX hhs
  have hmem : h' ∈ distanceSet X_P hs :=
    mem_distanceSet_of_mem_of_nonneg X_P hh' (le_of_lt hh'pos)
  exact chooseTransfer_ratio_gt_D hn g hs_pos hcard hmem hh'pos

lemma earlier_transfer_max_ratio_gt_D {n : ℕ} (hn : 10 ≤ n) (g : ℕ)
    {s : ℝ} (hs_pos : 0 < s) {X_P : Finset ℝ} {hs : List ℝ}
    (hX : X_P.card ≤ 2 ^ (Q n + 1)) (hhs : hs.length ≤ Q n)
    {h' : ℝ} (hh' : h' ∈ hs) (hh'pos : 0 < h') :
    D n < max
      (chooseTransfer n g s (distanceSet X_P hs) / h')
      (h' / chooseTransfer n g s (distanceSet X_P hs)) :=
  lt_max_iff.mpr (earlier_transfer_ratio_gt_D hn g hs_pos hX hhs hh' hh'pos)

/-- Lemma 2.6 conversion step (p. 5, line 212): if two transfers `0 < H' < H` in group `i`
satisfy `R_i < H / H' ∨ R_i < H' / H`, then `2 * H' / α_{i+1} < 2 * H / D`. -/
lemma two_mul_div_α_succ_lt_two_mul_div_D {n : ℕ} (hn : 10 ≤ n) (i : ℕ)
    {H H' : ℝ} (hH'pos : 0 < H') (hH'lt : H' < H)
    (hsep : R n i < H / H' ∨ R n i < H' / H) :
    2 * H' / α n (i + 1) < 2 * H / D n := by
  have hHpos : 0 < H := lt_trans hH'pos hH'lt
  have hR1 : 1 < R n i := one_lt_R hn i
  have hR_lt : R n i < H / H' := by
    rcases hsep with h1 | h2
    · exact h1
    · exfalso
      have hdiv_lt : H' / H < 1 := (div_lt_one hHpos).mpr hH'lt
      linarith
  rw [lt_div_iff₀ hH'pos] at hR_lt
  have hαpos : 0 < α n (i + 1) := α_succ_pos hn i
  have hDpos : 0 < D n := D_pos hn
  have hRD : R n i * α n (i + 1) = D n := R_mul_α_succ hn i
  rw [div_lt_div_iff₀ hαpos hDpos, ← hRD]
  nlinarith

/-- Final contradiction helper for Theorem 2.1 (p. 6, lines 222–224):
if `f ∈ F` and `c ∈ {1, 2}`, then `|f - c * h| < h / 2` is impossible for
`h = chooseTransfer n g s F`. -/
lemma not_abs_sub_coeff_mul_lt_half {n : ℕ} (hn : 10 ≤ n) (g : ℕ)
    {s : ℝ} (hs : 0 < s) {F : Finset ℝ} (hF : F.card < M n)
    {f c : ℝ} (hf : f ∈ F) (hc : c = 1 ∨ c = 2) :
    ¬ (|f - c * chooseTransfer n g s F| < chooseTransfer n g s F / 2) := by
  intro habs
  set h := chooseTransfer n g s F
  have hhpos : 0 < h := chooseTransfer_pos hn g hs F
  have hR3 : 3 < R n g := three_lt_R hn g
  have hRpos : 0 < R n g := R_pos hn g
  rw [abs_lt] at habs
  have hf_lo : h / 2 < f := by
    rcases hc with rfl | rfl <;> linarith
  have hf_hi : f < 3 * h := by
    rcases hc with rfl | rfl <;> linarith
  have hlo : h / R n g ≤ f := by
    have : h / R n g < h / 2 :=
      div_lt_div_of_pos_left hhpos (by norm_num) (by linarith)
    linarith
  have hhi : f ≤ R n g * h := by
    have : 3 * h < R n g * h := mul_lt_mul_of_pos_right hR3 hhpos
    linarith
  exact chooseTransfer_notMem_Icc hn g hs hF f hf ⟨hlo, hhi⟩

/-! ### 3. Deterministic 5-Least-Queried Buyer Selection (Eq. (2)) -/

/-- Deterministic total order on buyers `Fin n`: order by query count `cnt i`, breaking ties
by buyer index `i`. -/
def buyerLe {n : ℕ} (cnt : Fin n → ℕ) (i j : Fin n) : Prop :=
  cnt i < cnt j ∨ (cnt i = cnt j ∧ i ≤ j)

instance instDecidableRelBuyerLe {n : ℕ} (cnt : Fin n → ℕ) : DecidableRel (buyerLe cnt) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ (_ ∧ _)))

instance instTransBuyerLe {n : ℕ} (cnt : Fin n → ℕ) : IsTrans (Fin n) (buyerLe cnt) :=
  ⟨fun _ _ _ hab hbc => by
    simp only [buyerLe, Fin.le_iff_val_le_val] at *
    omega⟩

instance instAntisymmBuyerLe {n : ℕ} (cnt : Fin n → ℕ) : Std.Antisymm (buyerLe cnt) :=
  ⟨fun _ _ hab hba => by
    apply Fin.ext
    simp only [buyerLe, Fin.le_iff_val_le_val] at *
    omega⟩

instance instTotalBuyerLe {n : ℕ} (cnt : Fin n → ℕ) : Std.Total (buyerLe cnt) :=
  ⟨fun _ _ => by
    simp only [buyerLe, Fin.le_iff_val_le_val]
    omega⟩

/-- Deterministic list of the 5 least-queried buyers in `eligible`, sorted by `(cnt i, i)`. -/
def selectFiveList {n : ℕ} (cnt : Fin n → ℕ) (eligible : Finset (Fin n)) : List (Fin n) :=
  (eligible.sort (buyerLe cnt)).take 5

/-- Deterministic 5-element subset of `eligible` consisting of the 5 least-queried buyers. -/
def selectFive {n : ℕ} (cnt : Fin n → ℕ) (eligible : Finset (Fin n)) : Finset (Fin n) :=
  (selectFiveList cnt eligible).toFinset

lemma selectFiveList_nodup {n : ℕ} (cnt : Fin n → ℕ) (eligible : Finset (Fin n)) :
    (selectFiveList cnt eligible).Nodup :=
  (eligible.sort_nodup (buyerLe cnt)).take

lemma selectFiveList_length {n : ℕ} (cnt : Fin n → ℕ) {eligible : Finset (Fin n)}
    (h5 : 5 ≤ eligible.card) :
    (selectFiveList cnt eligible).length = 5 := by
  unfold selectFiveList
  rw [List.length_take, Finset.length_sort]
  omega

lemma selectFiveList_mem_eligible {n : ℕ} (cnt : Fin n → ℕ) {eligible : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ selectFiveList cnt eligible) :
    i ∈ eligible := by
  unfold selectFiveList at hi
  exact (Finset.mem_sort (buyerLe cnt)).mp (List.mem_of_mem_take hi)

lemma selectFive_subset {n : ℕ} (cnt : Fin n → ℕ) (eligible : Finset (Fin n)) :
    selectFive cnt eligible ⊆ eligible := by
  intro i hi
  unfold selectFive at hi
  rw [List.mem_toFinset] at hi
  exact selectFiveList_mem_eligible cnt hi

lemma selectFive_card_of_five_le {n : ℕ} (cnt : Fin n → ℕ) {eligible : Finset (Fin n)}
    (h5 : 5 ≤ eligible.card) :
    (selectFive cnt eligible).card = 5 := by
  unfold selectFive
  rw [List.toFinset_card_of_nodup (selectFiveList_nodup cnt eligible),
    selectFiveList_length cnt h5]

lemma selectFive_card {n : ℕ} (hn : 10 ≤ n) (cnt : Fin n → ℕ) {eligible : Finset (Fin n)}
    (helig : 5 * k n ≤ eligible.card) :
    (selectFive cnt eligible).card = 5 := by
  have hk := one_le_k hn
  exact selectFive_card_of_five_le cnt (by omega)

private lemma list_sum_map_eq_sum_toFinset {α : Type*} [DecidableEq α]
    (l : List α) (hl : l.Nodup) (f : α → ℕ) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.nodup_cons] at hl
      rw [List.toFinset_cons, List.map_cons, List.sum_cons,
        Finset.sum_insert (mt List.mem_toFinset.mp hl.1), ih hl.2]

private lemma sum_le_length_mul_of_forall_le {α : Type*}
    (l₁ : List α) (f : α → ℕ) (v : ℕ) (h : ∀ a ∈ l₁, f a ≤ v) :
    (l₁.map f).sum ≤ l₁.length * v := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha : f a ≤ v := h a List.mem_cons_self
      have ht : (t.map f).sum ≤ t.length * v :=
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      rw [Nat.add_mul, Nat.one_mul]
      omega

private lemma length_mul_sum_le_of_forall_le {α : Type*}
    (l₁ l₂ : List α) (f : α → ℕ) (h : ∀ a ∈ l₁, ∀ b ∈ l₂, f a ≤ f b) :
    l₂.length * (l₁.map f).sum ≤ l₁.length * (l₂.map f).sum := by
  induction l₂ with
  | nil => simp
  | cons b t ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hb : (l₁.map f).sum ≤ l₁.length * f b :=
        sum_le_length_mul_of_forall_le l₁ f (f b) (fun a ha => h a ha b List.mem_cons_self)
      have ht : t.length * (l₁.map f).sum ≤ l₁.length * (t.map f).sum :=
        ih (fun a ha x hx => h a ha x (List.mem_cons_of_mem b hx))
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      omega

private lemma sorted_take_sum_mul_length_le {α : Type*}
    (l : List α) (f : α → ℕ) (m : ℕ) (hm : m ≤ l.length)
    (hpair : l.Pairwise (fun i j => f i ≤ f j)) :
    l.length * ((l.take m).map f).sum ≤ m * (l.map f).sum := by
  set l₁ := l.take m
  set l₂ := l.drop m
  have hl : l₁ ++ l₂ = l := List.take_append_drop m l
  have hlen₁ : l₁.length = m := by
    simp only [l₁, List.length_take]
    omega
  rw [← hl] at hpair
  rw [List.pairwise_append] at hpair
  have hcross := length_mul_sum_le_of_forall_le l₁ l₂ f hpair.2.2
  have hlen : l.length = l₁.length + l₂.length := by
    rw [← hl, List.length_append]
  have hsum : (l.map f).sum = (l₁.map f).sum + (l₂.map f).sum := by
    rw [← hl, List.map_append, List.sum_append]
  rw [hlen, hsum, ← hlen₁, Nat.add_mul, Nat.mul_add]
  omega

/-- Average bound for `selectFive`: `eligible.card * ∑_{i ∈ selectFive} cnt i ≤ 5 * ∑_{i ∈ eligible} cnt i`. -/
lemma card_mul_selectFive_sum_le {n : ℕ} (cnt : Fin n → ℕ) {eligible : Finset (Fin n)}
    (h5 : 5 ≤ eligible.card) :
    eligible.card * (∑ i ∈ selectFive cnt eligible, cnt i) ≤
      5 * (∑ i ∈ eligible, cnt i) := by
  set l := eligible.sort (buyerLe cnt)
  have hlen : l.length = eligible.card := Finset.length_sort (buyerLe cnt)
  have hnodup : l.Nodup := eligible.sort_nodup (buyerLe cnt)
  have htoFin : l.toFinset = eligible := by
    ext x
    rw [List.mem_toFinset, Finset.mem_sort]
  have hpair : l.Pairwise (fun i j => cnt i ≤ cnt j) := by
    refine (eligible.pairwise_sort (buyerLe cnt)).imp ?_
    intro i j hij
    rcases hij with hlt | ⟨heq, _⟩ <;> omega
  have hsum_all : (l.map cnt).sum = ∑ i ∈ eligible, cnt i := by
    rw [list_sum_map_eq_sum_toFinset l hnodup cnt, htoFin]
  have hsum_sel : ((l.take 5).map cnt).sum = ∑ i ∈ selectFive cnt eligible, cnt i := by
    exact list_sum_map_eq_sum_toFinset (l.take 5) (selectFiveList_nodup cnt eligible) cnt
  have hineq := sorted_take_sum_mul_length_le l cnt 5 (by omega) hpair
  rwa [hlen, hsum_sel, hsum_all] at hineq

/-- Eq. (2) query-count bound: if `5 * k ≤ eligible.card` and `∑_{i ∈ eligible} cnt i ≤ k^2`,
then the 5 deterministically selected buyers satisfy `∑_{i ∈ selectFive} cnt i ≤ k`. -/
lemma selectFive_sum_le_k {n : ℕ} (hn : 10 ≤ n) (cnt : Fin n → ℕ)
    {eligible : Finset (Fin n)} (helig : 5 * k n ≤ eligible.card)
    (hsum : ∑ i ∈ eligible, cnt i ≤ (k n) ^ 2) :
    ∑ i ∈ selectFive cnt eligible, cnt i ≤ k n := by
  have hk : 1 ≤ k n := one_le_k hn
  have h5 : 5 ≤ eligible.card := by omega
  have h1 : (5 * k n) * (∑ i ∈ selectFive cnt eligible, cnt i) ≤
      eligible.card * (∑ i ∈ selectFive cnt eligible, cnt i) :=
    Nat.mul_le_mul_right _ helig
  have h2 : eligible.card * (∑ i ∈ selectFive cnt eligible, cnt i) ≤
      5 * (∑ i ∈ eligible, cnt i) :=
    card_mul_selectFive_sum_le cnt h5
  have h3 : 5 * (∑ i ∈ eligible, cnt i) ≤ (5 * k n) * k n := by
    have : 5 * (∑ i ∈ eligible, cnt i) ≤ 5 * (k n) ^ 2 := Nat.mul_le_mul_left 5 hsum
    have hsq : 5 * (k n) ^ 2 = (5 * k n) * k n := by ring
    omega
  exact Nat.le_of_mul_le_mul_left (le_trans h1 (le_trans h2 h3)) (by omega)

/-- Existence form of the 5-least-queried selection bound, witnessed by `selectFive cnt eligible`. -/
lemma exists_five_least_queried {n : ℕ} (hn : 10 ≤ n) (cnt : Fin n → ℕ)
    {eligible : Finset (Fin n)} (helig : 5 * k n ≤ eligible.card)
    (hsum : ∑ i ∈ eligible, cnt i ≤ (k n) ^ 2) :
    ∃ sel ⊆ eligible, sel.card = 5 ∧ ∑ i ∈ sel, cnt i ≤ k n :=
  ⟨selectFive cnt eligible,
    selectFive_subset cnt eligible,
    selectFive_card hn cnt helig,
    selectFive_sum_le_k hn cnt helig hsum⟩

/-! ### 4. Cell-Split Balance-Ratio Step and Induction (Lemma 2.3 Arithmetic Core) -/

/-- Every sign `σ ∈ {-1, 0, 1}` satisfies `|σ| ≤ 1`. -/
lemma abs_le_one_of_mem_signs {σ : ℝ} (hσ : σ ∈ ({-1, 0, 1} : Set ℝ)) : |σ| ≤ 1 := by
  rcases hσ with rfl | rfl | rfl <;> norm_num

/-- Positivity and two-sided bounds on cell density `1 + σ * (β / d)` when `|β| / d ≤ a < 1 / 4`. -/
lemma cell_density_bounds {d β a σ : ℝ} (hd : 0 < d) (ha0 : 0 ≤ a) (ha : a < 1 / 4)
    (hβ : |β| / d ≤ a) (hσ : |σ| ≤ 1) :
    3 / 4 < 1 + σ * (β / d) ∧ 1 + σ * (β / d) < 5 / 4 := by
  have habs_div : |β / d| ≤ a := by
    rwa [abs_div, abs_of_pos hd]
  have habs_mul : |σ * (β / d)| ≤ a := by
    rw [abs_mul]
    calc |σ| * |β / d| ≤ 1 * a := mul_le_mul hσ habs_div (abs_nonneg _) zero_le_one
      _ = a := one_mul a
  have hlt : |σ * (β / d)| < 1 / 4 := lt_of_le_of_lt habs_mul ha
  rw [abs_lt] at hlt
  have _ := ha0
  constructor <;> linarith

lemma cell_density_pos {d β a σ : ℝ} (hd : 0 < d) (ha0 : 0 ≤ a) (ha : a < 1 / 4)
    (hβ : |β| / d ≤ a) (hσ : |σ| ≤ 1) :
    0 < 1 + σ * (β / d) := by
  have h := (cell_density_bounds hd ha0 ha hβ hσ).1
  linarith

lemma cell_signed_value_pos {d β a σ : ℝ} (hd : 0 < d) (ha0 : 0 ≤ a) (ha : a < 1 / 4)
    (hβ : |β| / d ≤ a) (hσ : |σ| ≤ 1) :
    0 < d + σ * β := by
  have hdens := cell_density_pos hd ha0 ha hβ hσ
  have heq : d + σ * β = d * (1 + σ * (β / d)) := by
    field_simp [ne_of_gt hd]
  rw [heq]
  exact mul_pos hd hdens

/-- **Evaluation split balance-ratio step** (Lemma 2.3, p. 4):
splitting a cell of length `d > 0` and balance `|β| / d ≤ a < 1 / 4` at an interior point
with shorter side `0 < s ≤ d / 2` and transfer `0 < h < η₀ * s` (`0 < η₀ ≤ 1 / 64`) creates
new cell length `d_J = s` and retained length `d_R = d - s` with balances `h` and `β - h`
both having balance ratio at most `4 * (a + η₀)`. -/
lemma eval_split_step {d β a η₀ s h : ℝ}
    (hd : 0 < d) (ha0 : 0 ≤ a) (_ha : a < 1 / 4)
    (_hη0 : 0 < η₀) (_hη : η₀ ≤ 1 / 64)
    (hβ : |β| / d ≤ a)
    (hs0 : 0 < s) (hs : s ≤ d / 2)
    (hh0 : 0 < h) (hh : h < η₀ * s) :
    0 < s ∧
    s < 3 * d / 4 ∧
    |h| / s ≤ 4 * (a + η₀) ∧
    d / 4 < d - s ∧
    |β - h| / (d - s) ≤ 4 * (a + η₀) := by
  have hβ_le : |β| ≤ a * d := (div_le_iff₀ hd).mp hβ
  have habs_h : |h| = h := abs_of_pos hh0
  have hdJ_lt : s < 3 * d / 4 := by linarith
  have hdR_gt : d / 4 < d - s := by linarith
  have hdR_pos : 0 < d - s := by linarith
  have hη_pos : 0 < η₀ := by nlinarith
  have hratio_J : |h| / s ≤ 4 * (a + η₀) := by
    rw [div_le_iff₀ hs0, habs_h]
    nlinarith
  have hh_le_d : h ≤ η₀ * d := by nlinarith
  have hdiff_abs : |β - h| ≤ (a + η₀) * d := by
    calc |β - h| ≤ |β| + |h| := abs_sub _ _
      _ = |β| + h := by rw [habs_h]
      _ ≤ a * d + η₀ * d := by linarith
      _ = (a + η₀) * d := by ring
  have hratio_R : |β - h| / (d - s) ≤ 4 * (a + η₀) := by
    rw [div_le_iff₀ hdR_pos]
    have hd_le : d ≤ 4 * (d - s) := by linarith
    have haη_nn : 0 ≤ a + η₀ := by linarith
    calc |β - h| ≤ (a + η₀) * d := hdiff_abs
      _ ≤ (a + η₀) * (4 * (d - s)) := mul_le_mul_of_nonneg_left hd_le haη_nn
      _ = 4 * (a + η₀) * (d - s) := by ring
  exact ⟨hs0, hdJ_lt, hratio_J, hdR_gt, hratio_R⟩

/-- **Inversion split balance-ratio step** (Lemma 2.3, p. 4):
splitting a cell of length `d > 0` and balance `|β| / d ≤ a < 1 / 4` at smaller requested value
`0 < s ≤ (1 + a) * d / 2` for sign `|σ| ≤ 1` and transfer `0 < h < η₀ * s` (`0 < η₀ ≤ 1 / 64`)
places the new cell of length `d_J = s - σ * h` and retained length `d_R = d - d_J` so that
`d_J + σ * h = s` and both balance ratios are at most `4 * (a + η₀)`. -/
lemma inv_split_step {d β a η₀ s σ h : ℝ}
    (hd : 0 < d) (ha0 : 0 ≤ a) (ha : a < 1 / 4)
    (hη0 : 0 < η₀) (hη : η₀ ≤ 1 / 64)
    (hβ : |β| / d ≤ a)
    (hs0 : 0 < s) (hs : s ≤ (1 + a) * d / 2)
    (hσ : |σ| ≤ 1)
    (hh0 : 0 < h) (hh : h < η₀ * s) :
    (1 - η₀) * s ≤ s - σ * h ∧
    s - σ * h ≤ (1 + η₀) * s ∧
    0 < s - σ * h ∧
    s - σ * h < 3 * d / 4 ∧
    (s - σ * h) + σ * h = s ∧
    |h| / (s - σ * h) < 2 * η₀ ∧
    2 * η₀ ≤ 4 * (a + η₀) ∧
    |h| / (s - σ * h) ≤ 4 * (a + η₀) ∧
    d / 4 < d - (s - σ * h) ∧
    |β - h| / (d - (s - σ * h)) ≤ 4 * (a + η₀) := by
  have habs_h : |h| = h := abs_of_pos hh0
  have habs_σh : |σ * h| ≤ h := by
    rw [abs_mul, habs_h]
    calc |σ| * h ≤ 1 * h := mul_le_mul_of_nonneg_right hσ (le_of_lt hh0)
      _ = h := one_mul h
  have hσh_bounds : -h ≤ σ * h ∧ σ * h ≤ h := abs_le.mp habs_σh
  have hlo : (1 - η₀) * s ≤ s - σ * h := by linarith
  have hhi : s - σ * h ≤ (1 + η₀) * s := by linarith
  have hdJ_pos : 0 < s - σ * h := by
    have : 0 < (1 - η₀) * s := mul_pos (by linarith) hs0
    linarith
  have hs_lt : s < 5 * d / 8 := by nlinarith
  have hdJ_lt : s - σ * h < 3 * d / 4 := by
    have h1 : (1 + η₀) * s ≤ (65 / 64) * s := by nlinarith
    linarith
  have hval : (s - σ * h) + σ * h = s := sub_add_cancel s (σ * h)
  have hratio_J_lt : |h| / (s - σ * h) < 2 * η₀ := by
    rw [div_lt_iff₀ hdJ_pos, habs_h]
    have h2 : η₀ * s ≤ 2 * η₀ * ((1 - η₀) * s) := by nlinarith
    have h3 : 2 * η₀ * ((1 - η₀) * s) ≤ 2 * η₀ * (s - σ * h) :=
      mul_le_mul_of_nonneg_left hlo (by linarith)
    linarith
  have h2η_le : 2 * η₀ ≤ 4 * (a + η₀) := by linarith
  have hratio_J_le : |h| / (s - σ * h) ≤ 4 * (a + η₀) :=
    le_of_lt (lt_of_lt_of_le hratio_J_lt h2η_le)
  have hdR_gt : d / 4 < d - (s - σ * h) := by linarith
  have hdR_pos : 0 < d - (s - σ * h) := by linarith
  have hβ_le : |β| ≤ a * d := (div_le_iff₀ hd).mp hβ
  have hh_lt_d : h < η₀ * d := by
    have : s < d := by linarith
    have : η₀ * s < η₀ * d := mul_lt_mul_of_pos_left this hη0
    linarith
  have hdiff_abs : |β - h| ≤ (a + η₀) * d := by
    calc |β - h| ≤ |β| + |h| := abs_sub _ _
      _ = |β| + h := by rw [habs_h]
      _ ≤ a * d + η₀ * d := by linarith
      _ = (a + η₀) * d := by ring
  have hratio_R : |β - h| / (d - (s - σ * h)) ≤ 4 * (a + η₀) := by
    rw [div_le_iff₀ hdR_pos]
    have hd_le : d ≤ 4 * (d - (s - σ * h)) := by linarith
    have haη_nn : 0 ≤ a + η₀ := by linarith
    calc |β - h| ≤ (a + η₀) * d := hdiff_abs
      _ ≤ (a + η₀) * (4 * (d - (s - σ * h))) := mul_le_mul_of_nonneg_left hd_le haη_nn
      _ = 4 * (a + η₀) * (d - (s - σ * h)) := by ring
  exact ⟨hlo, hhi, hdJ_pos, hdJ_lt, hval, hratio_J_lt, h2η_le, hratio_J_le, hdR_gt, hratio_R⟩

/-- Recursive upper bound on `|β(C)| / |C|` after `t` splits:
`ratioBound n 0 = 0` and `ratioBound n (t + 1) = 4 * (ratioBound n t + η n)`. -/
noncomputable def ratioBound (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => 4 * (ratioBound n t + η n)

@[simp]
lemma ratioBound_zero (n : ℕ) : ratioBound n 0 = 0 := rfl

@[simp]
lemma ratioBound_succ (n t : ℕ) : ratioBound n (t + 1) = 4 * (ratioBound n t + η n) := rfl

lemma ratioBound_nonneg (n : ℕ) : ∀ t : ℕ, 0 ≤ ratioBound n t
  | 0 => le_rfl
  | t + 1 => by
      have ih := ratioBound_nonneg n t
      have hη := η_pos n
      simp only [ratioBound]
      linarith

private lemma three_mul_sum_four_pow_Icc :
    ∀ t : ℕ, 3 * (∑ j ∈ Finset.Icc 1 t, (4 : ℝ) ^ j) = (4 : ℝ) ^ (t + 1) - 4
  | 0 => by simp
  | t + 1 => by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1)]
      have ih := three_mul_sum_four_pow_Icc t
      have hpow : (4 : ℝ) ^ (t + 2) = 4 * (4 : ℝ) ^ (t + 1) := by ring
      linarith

/-- Closed-form geometric sum representation `ratioBound n t = η * ∑_{j = 1}^t 4^j` (Eq. on p. 4). -/
lemma ratioBound_eq_sum (n : ℕ) :
    ∀ t : ℕ, ratioBound n t = η n * ∑ j ∈ Finset.Icc 1 t, (4 : ℝ) ^ j
  | 0 => by simp
  | t + 1 => by
      rw [ratioBound_succ, ratioBound_eq_sum n t]
      have h1 := three_mul_sum_four_pow_Icc t
      have h2 := three_mul_sum_four_pow_Icc (t + 1)
      have hpow : (4 : ℝ) ^ (t + 2) = 4 * (4 : ℝ) ^ (t + 1) := by ring
      have hsum_step :
          4 * (∑ j ∈ Finset.Icc 1 t, (4 : ℝ) ^ j) + 4 =
            ∑ j ∈ Finset.Icc 1 (t + 1), (4 : ℝ) ^ j := by
        linarith
      calc 4 * (η n * ∑ j ∈ Finset.Icc 1 t, (4 : ℝ) ^ j + η n)
          = η n * (4 * (∑ j ∈ Finset.Icc 1 t, (4 : ℝ) ^ j) + 4) := by ring
        _ = η n * ∑ j ∈ Finset.Icc 1 (t + 1), (4 : ℝ) ^ j := by rw [hsum_step]

/-- For every `t ≤ Q`, `ratioBound n t < 1 / 12` (Lemma 2.3, p. 4, line 152). -/
lemma ratioBound_lt_one_div_12 (n : ℕ) {t : ℕ} (ht : t ≤ Q n) :
    ratioBound n t < 1 / 12 := by
  rw [ratioBound_eq_sum]
  have hsum : 3 * (∑ j ∈ Finset.Icc 1 t, (4 : ℝ) ^ j) = (4 : ℝ) ^ (t + 1) - 4 :=
    three_mul_sum_four_pow_Icc t
  have hpow : (4 : ℝ) ^ (t + 1) ≤ (4 : ℝ) ^ (Q n + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hlt : ∑ j ∈ Finset.Icc 1 t, (4 : ℝ) ^ j < (4 : ℝ) ^ (Q n + 1) / 3 := by
    linarith
  have hη : 0 < η n := η_pos n
  calc η n * ∑ j ∈ Finset.Icc 1 t, (4 : ℝ) ^ j
      < η n * ((4 : ℝ) ^ (Q n + 1) / 3) := mul_lt_mul_of_pos_left hlt hη
    _ = (4 : ℝ) ^ (Q n + 1) * η n / 3 := by ring
    _ = 1 / 12 := four_pow_Q_add_one_mul_η_div_three n

/-- For every `t ≤ Q`, `ratioBound n t < 1 / 4`. -/
lemma ratioBound_lt_one_div_four (n : ℕ) {t : ℕ} (ht : t ≤ Q n) :
    ratioBound n t < 1 / 4 :=
  lt_trans (ratioBound_lt_one_div_12 n ht) (by norm_num)

end LeanCubic.LowerBound
