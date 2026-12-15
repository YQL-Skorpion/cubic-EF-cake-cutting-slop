import Mathlib

/-!
# Section 2.2: Using the median to prepare a second division

This file formalizes Section 2.2 of `good_docs/near_cubic.tex` (lines 186–271, PDF pp. 4–5).

* **Order statistics.** The median rank `⌈p/2⌉`, sorting, and the fact that perturbing each
  entry by at most `δ` moves each order statistic by at most `δ`.
* **Make the pieces before setting the price.** The median score `q₀`, the two option rates
  `λ(1 ± (Q - q₀)/4)`, subtractive supporting prices, the premiums `d_i`, and the maximal
  block of premiums with successive gaps at most `g` around the median rank.
* **The first piece sets the division.** The price shift `c`, the net favorite with
  advantage `g/2` over the other family, and the balanced split inside `C`.
* **The second piece moves with the base.** The exact supply match, the raw shortfall `7η`,
  the augmented-base rematching, the combined credits with range `R = (9k+6)η`, and the
  physical outside margins `20γ - (9k+15)η`.
* **Changing units just once.** The prescribed plan on `C` with `S' > 3/4`, `β' = λ^15`,
  within-side shortfall `τ_{|C|}β'`, cross-side advantage `4β'`, and the pre-grant shortfalls
  `≤ τ_k` in every other positive group.

All statements use only recorded values. The facts imported from earlier sections
(maximum-weight matchings with least credits from Section 1, the accuracy of a successful
rounding attempt from Section 2.1) appear as hypotheses with the corresponding names.
-/

open Finset

namespace LeanAlmostCubic.Section2.SecondDiv

noncomputable section

/-! ## Order statistics -/

section OrderStatistics

variable {p : ℕ}

/-- The 0-indexed median rank `(p - 1) / 2`, i.e., the 1-indexed rank `⌈p/2⌉`. -/
def midRank (p : ℕ) (hp : 1 ≤ p) : Fin p := ⟨(p - 1) / 2, by omega⟩

theorem midRank_val (hp : 1 ≤ p) : (midRank p hp : ℕ) = (p - 1) / 2 := rfl

/-- In 1-indexed terms the median rank is `(p + 1) / 2`. -/
theorem midRank_succ (hp : 1 ≤ p) : (midRank p hp : ℕ) + 1 = (p + 1) / 2 := by
  simp only [midRank]; omega

/-- In 1-indexed terms the median rank is `⌈p/2⌉`. -/
theorem midRank_succ_eq_ceil (hp : 1 ≤ p) : (midRank p hp : ℕ) + 1 = ⌈(p : ℝ) / 2⌉₊ := by
  rw [midRank_succ hp]
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' p
  · have ht : 1 ≤ t := by omega
    have h1 : (2 * t + 1) / 2 = t := by omega
    rw [h1, eq_comm, Nat.ceil_eq_iff (by omega)]
    push_cast
    rw [Nat.cast_sub ht]
    push_cast
    constructor <;> linarith
  · have h1 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    rw [h1, eq_comm, Nat.ceil_eq_iff (by omega), Nat.add_sub_cancel]
    push_cast
    constructor <;> linarith

/-- At most `p/2` ranks lie strictly below the median rank. -/
theorem midRank_le_half (hp : 1 ≤ p) : (midRank p hp : ℕ) ≤ p / 2 := by
  simp only [midRank]; omega

/-- At most `p/2` ranks lie strictly above the median rank. -/
theorem sub_midRank_le_half (hp : 1 ≤ p) : p - 1 - (midRank p hp : ℕ) ≤ p / 2 := by
  simp only [midRank]; omega

/-- The values of `v` in nondecreasing order. -/
def sorted (v : Fin p → ℝ) : Fin p → ℝ := v ∘ Tuple.sort v

theorem sorted_monotone (v : Fin p → ℝ) : Monotone (sorted v) := Tuple.monotone_sort v

/-- Order statistics are monotone in the data. Here `σ` and `τ` are any sorting
permutations of `x` and `y`. -/
theorem orderStat_le {x y : Fin p → ℝ} {σ τ : Equiv.Perm (Fin p)} {δ : ℝ}
    (hσ : Monotone (x ∘ σ)) (hτ : Monotone (y ∘ τ)) (hxy : ∀ i, x i ≤ y i + δ) (r : Fin p) :
    x (σ r) ≤ y (τ r) + δ := by
  classical
  have hne : ((Iic r).map τ.toEmbedding ∩ (Ici r).map σ.toEmbedding).Nonempty := by
    apply inter_nonempty_of_card_lt_card_add_card (subset_univ _) (subset_univ _)
    simp only [card_univ, Fintype.card_fin, card_map, Fin.card_Iic, Fin.card_Ici]
    omega
  obtain ⟨i, hi⟩ := hne
  simp only [mem_inter, mem_map, mem_Iic, mem_Ici, Equiv.coe_toEmbedding] at hi
  obtain ⟨⟨a, ha, rfl⟩, ⟨b, hb, hb'⟩⟩ := hi
  have h1 : x (σ r) ≤ x (σ b) := hσ hb
  have h2 : y (τ a) ≤ y (τ r) := hτ ha
  rw [hb'] at h1
  linarith [hxy (τ a)]

/-- **Order-statistic perturbation.** If every entry moves by at most `δ`, then every order
statistic moves by at most `δ`. -/
theorem orderStat_perturb {x y : Fin p → ℝ} {σ τ : Equiv.Perm (Fin p)} {δ : ℝ}
    (hσ : Monotone (x ∘ σ)) (hτ : Monotone (y ∘ τ)) (hxy : ∀ i, |x i - y i| ≤ δ)
    (r : Fin p) : |x (σ r) - y (τ r)| ≤ δ := by
  have h1 := orderStat_le hσ hτ (fun i => by linarith [(abs_le.1 (hxy i)).2]) r
  have h2 := orderStat_le hτ hσ (fun i => by linarith [(abs_le.1 (hxy i)).1]) r
  rw [abs_le]; constructor <;> linarith

/-- The order-statistic perturbation lemma for the sorted sequences. -/
theorem sorted_perturb {x y : Fin p → ℝ} {δ : ℝ} (hxy : ∀ i, |x i - y i| ≤ δ) (r : Fin p) :
    |sorted x r - sorted y r| ≤ δ :=
  orderStat_perturb (Tuple.monotone_sort x) (Tuple.monotone_sort y) hxy r

/-- Any two sorting permutations give the same order statistics. -/
theorem orderStat_eq {x : Fin p → ℝ} {σ τ : Equiv.Perm (Fin p)}
    (hσ : Monotone (x ∘ σ)) (hτ : Monotone (x ∘ τ)) (r : Fin p) : x (σ r) = x (τ r) := by
  have := orderStat_perturb (δ := 0) hσ hτ (fun i => by simp) r
  rwa [abs_nonpos_iff, sub_eq_zero] at this

end OrderStatistics

/-! ## Make the pieces before setting the price -/

section Rates

variable {p m : ℕ}

/-- The score `q_i = ∫ Q dv_i` of buyer `i` in normalized units. -/
def qScore (Q : Fin m → ℝ) (val : Fin p → Fin m → ℝ) (i : Fin p) : ℝ := ∑ c, Q c * val i c

/-- The median score `q₀`, the score at rank `⌈p/2⌉` in increasing order. -/
def medScore (hp : 1 ≤ p) (Q : Fin m → ℝ) (val : Fin p → Fin m → ℝ) : ℝ :=
  sorted (qScore Q val) (midRank p hp)

/-- The rate `λ(1 + (Q - q₀)/4)` of the family `X`. -/
def rateX (lam : ℝ) (Q : Fin m → ℝ) (q₀ : ℝ) (c : Fin m) : ℝ := lam * (1 + (Q c - q₀) / 4)

/-- The rate `λ(1 - (Q - q₀)/4)` of the family `Y`. -/
def rateY (lam : ℝ) (Q : Fin m → ℝ) (q₀ : ℝ) (c : Fin m) : ℝ := lam * (1 - (Q c - q₀) / 4)

/-- The planned value `∫ f dv_i` of an addition at the step rate `f`. -/
def planVal (f : Fin m → ℝ) (val : Fin p → Fin m → ℝ) (i : Fin p) : ℝ := ∑ c, f c * val i c

theorem abs_qScore_le {Q : Fin m → ℝ} {val : Fin p → Fin m → ℝ} (hQ : ∀ c, |Q c| ≤ 1)
    (hval0 : ∀ i c, 0 ≤ val i c) (hval1 : ∀ i, ∑ c, val i c = 1) (i : Fin p) :
    |qScore Q val i| ≤ 1 := by
  calc |qScore Q val i| ≤ ∑ c, |Q c * val i c| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ c, val i c := by
        apply sum_le_sum; intro c _
        rw [abs_mul, abs_of_nonneg (hval0 i c)]
        exact mul_le_of_le_one_left (hval0 i c) (hQ c)
    _ = 1 := hval1 i

theorem abs_medScore_le (hp : 1 ≤ p) {Q : Fin m → ℝ} {val : Fin p → Fin m → ℝ}
    (hQ : ∀ c, |Q c| ≤ 1) (hval0 : ∀ i c, 0 ≤ val i c) (hval1 : ∀ i, ∑ c, val i c = 1) :
    |medScore hp Q val| ≤ 1 :=
  abs_qScore_le hQ hval0 hval1 _

/-- The rate of `X` lies between `λ/2` and `3λ/2`. -/
theorem rateX_mem {lam q₀ : ℝ} {Q : Fin m → ℝ} (hlam : 0 ≤ lam) (hQ : ∀ c, |Q c| ≤ 1)
    (hq₀ : |q₀| ≤ 1) (c : Fin m) :
    lam / 2 ≤ rateX lam Q q₀ c ∧ rateX lam Q q₀ c ≤ 3 * lam / 2 := by
  have h1 := abs_le.1 (hQ c); have h2 := abs_le.1 hq₀
  unfold rateX; constructor <;> nlinarith

/-- The rate of `Y` lies between `λ/2` and `3λ/2`. -/
theorem rateY_mem {lam q₀ : ℝ} {Q : Fin m → ℝ} (hlam : 0 ≤ lam) (hQ : ∀ c, |Q c| ≤ 1)
    (hq₀ : |q₀| ≤ 1) (c : Fin m) :
    lam / 2 ≤ rateY lam Q q₀ c ∧ rateY lam Q q₀ c ≤ 3 * lam / 2 := by
  have h1 := abs_le.1 (hQ c); have h2 := abs_le.1 hq₀
  unfold rateY; constructor <;> nlinarith

/-- The `p` copies of each family together use the constant rate `2pλ`. -/
theorem rate_total (p : ℕ) (lam q₀ : ℝ) (Q : Fin m → ℝ) (c : Fin m) :
    (p : ℝ) * rateX lam Q q₀ c + (p : ℝ) * rateY lam Q q₀ c = 2 * (p : ℝ) * lam := by
  unfold rateX rateY; ring

/-- The planned difference between the two families is `(λ/2)(q_i - q₀)`. -/
theorem planVal_rateX_sub_rateY {lam q₀ : ℝ} {Q : Fin m → ℝ} {val : Fin p → Fin m → ℝ}
    (hval1 : ∀ i, ∑ c, val i c = 1) (i : Fin p) :
    planVal (rateX lam Q q₀) val i - planVal (rateY lam Q q₀) val i
      = lam / 2 * (qScore Q val i - q₀) := by
  have h : ∀ c, rateX lam Q q₀ c * val i c - rateY lam Q q₀ c * val i c
      = lam / 2 * (Q c * val i c) - lam / 2 * q₀ * val i c := by
    intro c; unfold rateX rateY; ring
  unfold planVal qScore
  rw [← sum_sub_distrib, sum_congr rfl (fun c _ => h c), sum_sub_distrib, ← mul_sum,
    ← mul_sum, hval1]
  ring

/-- A planned value at a rate between `λ/2` and `3λ/2` lies between `λ/2` and `3λ/2`. -/
theorem planVal_mem {lam : ℝ} {f : Fin m → ℝ} {val : Fin p → Fin m → ℝ}
    (hf : ∀ c, lam / 2 ≤ f c ∧ f c ≤ 3 * lam / 2) (hval0 : ∀ i c, 0 ≤ val i c)
    (hval1 : ∀ i, ∑ c, val i c = 1) (i : Fin p) :
    lam / 2 ≤ planVal f val i ∧ planVal f val i ≤ 3 * lam / 2 := by
  unfold planVal
  constructor
  · calc lam / 2 = ∑ c, lam / 2 * val i c := by rw [← mul_sum, hval1, mul_one]
      _ ≤ ∑ c, f c * val i c :=
          sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hf c).1 (hval0 i c)
  · calc ∑ c, f c * val i c ≤ ∑ c, 3 * lam / 2 * val i c :=
          sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hf c).2 (hval0 i c)
      _ = 3 * lam / 2 := by rw [← mul_sum, hval1, mul_one]

end Rates

/-! ### Subtractive supporting prices for one family -/

section Prices

variable {p : ℕ}

/-- Subtractive supporting prices of minimum zero for the matching `M` of the `p` copies of one
family to the `p` positive buyers. Here `raw i j` is buyer `i`'s recorded value of copy `j`. -/
structure SubtractivePrices (raw : Fin p → Fin p → ℝ) (M : Equiv.Perm (Fin p))
    (price : Fin p → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ price j
  exists_zero : ∃ j₀, price j₀ = 0
  support : ∀ i j, raw i j - price j ≤ raw i (M i) - price (M i)

namespace SubtractivePrices

variable {raw : Fin p → Fin p → ℝ} {M : Equiv.Perm (Fin p)} {price : Fin p → ℝ}

/-- Supporting prices certify that `M` is a maximum-weight matching. -/
theorem maxWeight (h : SubtractivePrices raw M price) (σ : Equiv.Perm (Fin p)) :
    ∑ i, raw i (σ i) ≤ ∑ i, raw i (M i) := by
  have h1 : ∑ i, (raw i (σ i) - price (σ i)) ≤ ∑ i, (raw i (M i) - price (M i)) :=
    sum_le_sum fun i _ => h.support i (σ i)
  have h2 : ∑ i, price (σ i) = ∑ i, price (M i) := by
    rw [Equiv.sum_comp σ price, Equiv.sum_comp M price]
  rw [sum_sub_distrib, sum_sub_distrib, h2] at h1
  linarith

/-- Each price is at most `2e`, by comparison with a free copy, when every raw value in a row
is within `e` of the row's plan. -/
theorem price_le (h : SubtractivePrices raw M price) {plan : Fin p → ℝ} {e : ℝ}
    (hraw : ∀ i j, |raw i j - plan i| ≤ e) (j : Fin p) : price j ≤ 2 * e := by
  obtain ⟨j₀, hj₀⟩ := h.exists_zero
  have hs := h.support (M.symm j) j₀
  rw [Equiv.apply_symm_apply, hj₀] at hs
  have h1 := abs_le.1 (hraw (M.symm j) j); have h2 := abs_le.1 (hraw (M.symm j) j₀)
  linarith

/-- The best net value of buyer `i` in the family. -/
def bestNet (raw : Fin p → Fin p → ℝ) (M : Equiv.Perm (Fin p)) (price : Fin p → ℝ)
    (i : Fin p) : ℝ := raw i (M i) - price (M i)

theorem net_le_bestNet (h : SubtractivePrices raw M price) (i j : Fin p) :
    raw i j - price j ≤ bestNet raw M price i := h.support i j

theorem bestNet_le_raw (h : SubtractivePrices raw M price) (i : Fin p) :
    bestNet raw M price i ≤ raw i (M i) := by
  unfold bestNet; linarith [h.nonneg (M i)]

theorem exists_raw_le_bestNet (h : SubtractivePrices raw M price) (i : Fin p) :
    ∃ j, raw i j ≤ bestNet raw M price i := by
  obtain ⟨j₀, hj₀⟩ := h.exists_zero
  exact ⟨j₀, by simpa [hj₀] using h.net_le_bestNet i j₀⟩

/-- A buyer's best net value in a family lies between the smallest and largest raw values in
her row. -/
theorem bestNet_mem (h : SubtractivePrices raw M price) (hne : (univ : Finset (Fin p)).Nonempty)
    (i : Fin p) :
    univ.inf' hne (raw i) ≤ bestNet raw M price i ∧
      bestNet raw M price i ≤ univ.sup' hne (raw i) := by
  obtain ⟨j, hj⟩ := h.exists_raw_le_bestNet i
  exact ⟨(inf'_le _ (mem_univ j)).trans hj,
    (h.bestNet_le_raw i).trans (le_sup' (raw i) (mem_univ (M i)))⟩

/-- If every raw value in row `i` is within `e` of `plan`, so is the best net value. -/
theorem abs_bestNet_sub_le (h : SubtractivePrices raw M price) {i : Fin p} {plan e : ℝ}
    (hrow : ∀ j, |raw i j - plan| ≤ e) : |bestNet raw M price i - plan| ≤ e := by
  obtain ⟨j, hj⟩ := h.exists_raw_le_bestNet i
  have h1 := abs_le.1 (hrow j); have h2 := abs_le.1 (hrow (M i))
  have h3 := h.bestNet_le_raw i
  rw [abs_le]; constructor <;> linarith

end SubtractivePrices

end Prices

/-! ### The premiums of a successful attempt -/

/-- `u` disjoint designated pairs `(pa t, pb t)` among the `p` positive buyers. -/
structure DesigPairs (p u : ℕ) where
  pa : Fin u → Fin p
  pb : Fin u → Fin p
  pa_inj : Function.Injective pa
  pb_inj : Function.Injective pb
  disjoint : ∀ t t', pa t ≠ pb t'

/-- Buyer `i` is designated, i.e., she belongs to a designated pair. -/
def DesigPairs.IsDesig {p u : ℕ} (D : DesigPairs p u) (i : Fin p) : Prop :=
  ∃ t, D.pa t = i ∨ D.pb t = i

/-- The two option families. -/
inductive Fam
  | X
  | Y
  deriving DecidableEq

instance : Fintype Fam := ⟨{.X, .Y}, fun F => by cases F <;> simp⟩

theorem Fam.card : Fintype.card Fam = 2 := rfl

/-- The recorded data of a successful attempt at a restart. There are `p` positive buyers,
`m` recorded cells carrying the statistic `Q`, and `u` designated pairs. We round `p` copies of
each option family. `rawX i j` is buyer `i`'s recorded value of copy `j` of `X`, accurate to `η`
in every positive row and to `ε` for the designated buyers. Each family is matched to the
buyers by maximum weight with subtractive supporting prices of minimum zero. The field
`desig_sep` is the displayed inequality `(λ/2)|q_i - q_j| - 4ε > pg` (see
`desig_sep_of_params` for its derivation from `|q_i - q_j| ≥ ξ/(2mu)`). -/
structure Attempt (p m u : ℕ) where
  hp : 1 ≤ p
  lam : ℝ
  eta : ℝ
  eps : ℝ
  g : ℝ
  Q : Fin m → ℝ
  val : Fin p → Fin m → ℝ
  pairs : DesigPairs p u
  rawX : Fin p → Fin p → ℝ
  rawY : Fin p → Fin p → ℝ
  MX : Equiv.Perm (Fin p)
  MY : Equiv.Perm (Fin p)
  priceX : Fin p → ℝ
  priceY : Fin p → ℝ
  lam_nonneg : 0 ≤ lam
  g_pos : 0 < g
  pg_le : (p : ℝ) * g ≤ eta
  two_eta_le : 2 * eta ≤ lam
  abs_Q_le : ∀ c, |Q c| ≤ 1
  val_nonneg : ∀ i c, 0 ≤ val i c
  val_sum : ∀ i, ∑ c, val i c = 1
  rawX_close : ∀ i j, |rawX i j - planVal (rateX lam Q (medScore hp Q val)) val i| ≤ eta
  rawY_close : ∀ i j, |rawY i j - planVal (rateY lam Q (medScore hp Q val)) val i| ≤ eta
  rawX_close_desig : ∀ i, pairs.IsDesig i → ∀ j,
    |rawX i j - planVal (rateX lam Q (medScore hp Q val)) val i| ≤ eps
  rawY_close_desig : ∀ i, pairs.IsDesig i → ∀ j,
    |rawY i j - planVal (rateY lam Q (medScore hp Q val)) val i| ≤ eps
  desig_sep : ∀ t, (p : ℝ) * g
    < lam / 2 * |qScore Q val (pairs.pa t) - qScore Q val (pairs.pb t)| - 4 * eps
  pricesX : SubtractivePrices rawX MX priceX
  pricesY : SubtractivePrices rawY MY priceY

namespace Attempt

variable {p m u : ℕ} (A : Attempt p m u)

/-- The score `q_i`. -/
def q (i : Fin p) : ℝ := qScore A.Q A.val i

/-- The median score `q₀`. -/
def q₀ : ℝ := medScore A.hp A.Q A.val

/-- The raw values of a family. -/
def raw : Fam → Fin p → Fin p → ℝ
  | .X => A.rawX
  | .Y => A.rawY

/-- The maximum-weight matching of a family. -/
def M : Fam → Equiv.Perm (Fin p)
  | .X => A.MX
  | .Y => A.MY

/-- The original subtractive prices of a family. -/
def price : Fam → Fin p → ℝ
  | .X => A.priceX
  | .Y => A.priceY

/-- The rate of a family. -/
def rate : Fam → Fin m → ℝ
  | .X => rateX A.lam A.Q A.q₀
  | .Y => rateY A.lam A.Q A.q₀

/-- The planned value of a family for buyer `i`. -/
def plan (F : Fam) (i : Fin p) : ℝ := planVal (A.rate F) A.val i

/-- Buyer `i`'s best net value in family `F` at the original prices. -/
def net (F : Fam) (i : Fin p) : ℝ := SubtractivePrices.bestNet (A.raw F) (A.M F) (A.price F) i

/-- The premium `d_i`, best net value in `X` minus best net value in `Y`. -/
def prem (i : Fin p) : ℝ := A.net .X i - A.net .Y i

theorem prices (F : Fam) : SubtractivePrices (A.raw F) (A.M F) (A.price F) := by
  cases F
  exacts [A.pricesX, A.pricesY]

theorem raw_close (F : Fam) (i j : Fin p) : |A.raw F i j - A.plan F i| ≤ A.eta := by
  cases F
  exacts [A.rawX_close i j, A.rawY_close i j]

theorem raw_close_desig (F : Fam) {i : Fin p} (hi : A.pairs.IsDesig i) (j : Fin p) :
    |A.raw F i j - A.plan F i| ≤ A.eps := by
  cases F
  exacts [A.rawX_close_desig i hi j, A.rawY_close_desig i hi j]

theorem abs_q_le (i : Fin p) : |A.q i| ≤ 1 := abs_qScore_le A.abs_Q_le A.val_nonneg A.val_sum i

theorem abs_q₀_le : |A.q₀| ≤ 1 := abs_medScore_le A.hp A.abs_Q_le A.val_nonneg A.val_sum

/-- Both rates lie between `λ/2` and `3λ/2`. -/
theorem rate_mem (F : Fam) (c : Fin m) :
    A.lam / 2 ≤ A.rate F c ∧ A.rate F c ≤ 3 * A.lam / 2 := by
  cases F
  exacts [rateX_mem A.lam_nonneg A.abs_Q_le A.abs_q₀_le c,
    rateY_mem A.lam_nonneg A.abs_Q_le A.abs_q₀_le c]

theorem plan_mem (F : Fam) (i : Fin p) :
    A.lam / 2 ≤ A.plan F i ∧ A.plan F i ≤ 3 * A.lam / 2 :=
  planVal_mem (A.rate_mem F) A.val_nonneg A.val_sum i

/-- The planned difference `(λ/2)(q_i - q₀)` between the two families. -/
theorem plan_X_sub_Y (i : Fin p) : A.plan .X i - A.plan .Y i = A.lam / 2 * (A.q i - A.q₀) :=
  planVal_rateX_sub_rateY A.val_sum i

theorem price_nonneg (F : Fam) (j : Fin p) : 0 ≤ A.price F j := (A.prices F).nonneg j

/-- Each price is at most `2η`, by comparison with a free copy. -/
theorem price_le (F : Fam) (j : Fin p) : A.price F j ≤ 2 * A.eta :=
  (A.prices F).price_le (A.raw_close F) j

theorem priceX_le (j : Fin p) : A.priceX j ≤ 2 * A.eta := A.price_le .X j

theorem priceY_le (j : Fin p) : A.priceY j ≤ 2 * A.eta := A.price_le .Y j

/-- A buyer's best net value in a family lies between the smallest and largest raw values in
her row. -/
theorem net_mem (F : Fam) (i : Fin p) :
    univ.inf' ⟨⟨0, A.hp⟩, mem_univ _⟩ (A.raw F i) ≤ A.net F i ∧
      A.net F i ≤ univ.sup' ⟨⟨0, A.hp⟩, mem_univ _⟩ (A.raw F i) :=
  (A.prices F).bestNet_mem _ i

theorem net_le (F : Fam) (i j : Fin p) : A.raw F i j - A.price F j ≤ A.net F i :=
  (A.prices F).net_le_bestNet i j

theorem abs_net_sub_plan (F : Fam) (i : Fin p) : |A.net F i - A.plan F i| ≤ A.eta :=
  (A.prices F).abs_bestNet_sub_le (A.raw_close F i)

theorem abs_net_sub_plan_desig (F : Fam) {i : Fin p} (hi : A.pairs.IsDesig i) :
    |A.net F i - A.plan F i| ≤ A.eps :=
  (A.prices F).abs_bestNet_sub_le (A.raw_close_desig F hi)

/-- Every raw copy is at most `2η` above its family's net maximum. -/
theorem raw_le_net (F : Fam) (i j : Fin p) : A.raw F i j ≤ A.net F i + 2 * A.eta := by
  linarith [A.net_le F i j, A.price_le F j]

/-- Every raw copy is at least `2η` below its family's net maximum. -/
theorem net_le_raw (F : Fam) (i j : Fin p) : A.net F i ≤ A.raw F i j + 2 * A.eta := by
  linarith [(abs_le.1 (A.abs_net_sub_plan F i)).2, (abs_le.1 (A.raw_close F i j)).1]

theorem raw_nonneg (F : Fam) (i j : Fin p) : 0 ≤ A.raw F i j := by
  linarith [(abs_le.1 (A.raw_close F i j)).1, (A.plan_mem F i).1, A.two_eta_le]

theorem eta_nonneg : 0 ≤ A.eta := by
  have : 0 ≤ (p : ℝ) * A.g := mul_nonneg (Nat.cast_nonneg p) A.g_pos.le
  linarith [A.pg_le]

theorem g_le_eta : A.g ≤ A.eta := by
  have : (1 : ℝ) ≤ p := by exact_mod_cast A.hp
  nlinarith [A.pg_le, A.g_pos]

/-- The premium is within `2η` of `(λ/2)(q_i - q₀)`. -/
theorem prem_close (i : Fin p) : |A.prem i - A.lam / 2 * (A.q i - A.q₀)| ≤ 2 * A.eta := by
  have h1 := abs_le.1 (A.abs_net_sub_plan .X i); have h2 := abs_le.1 (A.abs_net_sub_plan .Y i)
  have h3 := A.plan_X_sub_Y i
  unfold prem; rw [abs_le]; constructor <;> linarith

/-- For designated buyers the premium is within `2ε` of `(λ/2)(q_i - q₀)`. -/
theorem prem_close_desig {i : Fin p} (hi : A.pairs.IsDesig i) :
    |A.prem i - A.lam / 2 * (A.q i - A.q₀)| ≤ 2 * A.eps := by
  have h1 := abs_le.1 (A.abs_net_sub_plan_desig .X hi)
  have h2 := abs_le.1 (A.abs_net_sub_plan_desig .Y hi)
  have h3 := A.plan_X_sub_Y i
  unfold prem; rw [abs_le]; constructor <;> linarith

/-- The premium at rank `⌈p/2⌉` is within `2η` of zero, for any sorting permutation. -/
theorem abs_prem_mid (perm : Equiv.Perm (Fin p)) (hmono : Monotone (A.prem ∘ perm)) :
    |A.prem (perm (midRank p A.hp))| ≤ 2 * A.eta := by
  set w : Fin p → ℝ := fun i => A.lam / 2 * (A.q i - A.q₀) with hw
  have hσ : Monotone (w ∘ Tuple.sort (qScore A.Q A.val)) := by
    intro r s hrs
    have := Tuple.monotone_sort (qScore A.Q A.val) hrs
    simp only [Function.comp_apply, hw, q] at this ⊢
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [A.lam_nonneg])
  have h := orderStat_perturb hmono hσ A.prem_close (midRank p A.hp)
  have h0 : w (Tuple.sort (qScore A.Q A.val) (midRank p A.hp)) = 0 := by
    simp only [hw, q, q₀, medScore, sorted, Function.comp_apply, sub_self, mul_zero]
  rwa [h0, sub_zero] at h

/-- The sorted premium at rank `⌈p/2⌉` is within `2η` of zero. -/
theorem abs_sorted_prem_mid : |sorted A.prem (midRank p A.hp)| ≤ 2 * A.eta :=
  A.abs_prem_mid _ (Tuple.monotone_sort A.prem)

/-- The premiums of a designated pair differ by more than `pg`. -/
theorem prem_sep (t : Fin u) :
    (p : ℝ) * A.g < |A.prem (A.pairs.pa t) - A.prem (A.pairs.pb t)| := by
  set a := A.pairs.pa t; set b := A.pairs.pb t
  have ha := A.prem_close_desig (i := a) ⟨t, Or.inl rfl⟩
  have hb := A.prem_close_desig (i := b) ⟨t, Or.inr rfl⟩
  have h3 := abs_add_three (A.prem a - A.prem b) (-(A.prem a - A.lam / 2 * (A.q a - A.q₀)))
    (A.prem b - A.lam / 2 * (A.q b - A.q₀))
  have h4 : A.prem a - A.prem b + -(A.prem a - A.lam / 2 * (A.q a - A.q₀))
      + (A.prem b - A.lam / 2 * (A.q b - A.q₀)) = A.lam / 2 * (A.q a - A.q b) := by ring
  rw [h4, abs_neg, abs_mul, abs_of_nonneg (by linarith [A.lam_nonneg] : (0 : ℝ) ≤ A.lam / 2)]
    at h3
  have h5 : (p : ℝ) * A.g < A.lam / 2 * |A.q a - A.q b| - 4 * A.eps := A.desig_sep t
  linarith

end Attempt

/-! ### The maximal block of small gaps around the median rank -/

section GapBlock

variable {p : ℕ}

/-- A maximal block of consecutive ranks `lo, …, hi` containing `r₀` in which all successive
gaps of `d` are at most `g`. Maximality means that the gaps just outside are larger than `g`. -/
structure GapBlock (d : Fin p → ℝ) (g : ℝ) (r₀ : Fin p) where
  lo : Fin p
  hi : Fin p
  lo_le : lo ≤ r₀
  le_hi : r₀ ≤ hi
  gap_le : ∀ r s : Fin p, lo ≤ r → s ≤ hi → (s : ℕ) = r + 1 → d s - d r ≤ g
  gap_lo : ∀ r : Fin p, (r : ℕ) + 1 = lo → g < d lo - d r
  gap_hi : ∀ s : Fin p, (s : ℕ) = hi + 1 → g < d s - d hi

/-- The candidates for the lower end of the block. -/
def GapBlock.loSet (d : Fin p → ℝ) (g : ℝ) (r₀ : Fin p) : Finset (Fin p) := by
  classical
  exact univ.filter fun l : Fin p =>
    l ≤ r₀ ∧ ∀ r s : Fin p, l ≤ r → (s : ℕ) = r + 1 → s ≤ r₀ → d s - d r ≤ g

/-- The candidates for the upper end of the block. -/
def GapBlock.hiSet (d : Fin p → ℝ) (g : ℝ) (r₀ : Fin p) : Finset (Fin p) := by
  classical
  exact univ.filter fun h : Fin p =>
    r₀ ≤ h ∧ ∀ r s : Fin p, r₀ ≤ r → (s : ℕ) = r + 1 → s ≤ h → d s - d r ≤ g

theorem GapBlock.mem_loSet {d : Fin p → ℝ} {g : ℝ} {r₀ l : Fin p} :
    l ∈ GapBlock.loSet d g r₀ ↔
      l ≤ r₀ ∧ ∀ r s : Fin p, l ≤ r → (s : ℕ) = r + 1 → s ≤ r₀ → d s - d r ≤ g := by
  classical
  unfold GapBlock.loSet; convert mem_filter (s := univ) using 1; simp

theorem GapBlock.mem_hiSet {d : Fin p → ℝ} {g : ℝ} {r₀ h : Fin p} :
    h ∈ GapBlock.hiSet d g r₀ ↔
      r₀ ≤ h ∧ ∀ r s : Fin p, r₀ ≤ r → (s : ℕ) = r + 1 → s ≤ h → d s - d r ≤ g := by
  classical
  unfold GapBlock.hiSet; convert mem_filter (s := univ) using 1; simp

theorem GapBlock.self_mem_loSet (d : Fin p → ℝ) (g : ℝ) (r₀ : Fin p) :
    r₀ ∈ GapBlock.loSet d g r₀ := by
  rw [GapBlock.mem_loSet]
  refine ⟨le_rfl, fun r s h1 h2 h3 => ?_⟩
  rw [Fin.le_iff_val_le_val] at h1 h3; omega

theorem GapBlock.self_mem_hiSet (d : Fin p → ℝ) (g : ℝ) (r₀ : Fin p) :
    r₀ ∈ GapBlock.hiSet d g r₀ := by
  rw [GapBlock.mem_hiSet]
  refine ⟨le_rfl, fun r s h1 h2 h3 => ?_⟩
  rw [Fin.le_iff_val_le_val] at h1 h3; omega

/-- The maximal block containing `r₀`. -/
def GapBlock.canonical (d : Fin p → ℝ) (g : ℝ) (r₀ : Fin p) : GapBlock d g r₀ :=
  let lo := (GapBlock.loSet d g r₀).min' ⟨r₀, GapBlock.self_mem_loSet d g r₀⟩
  let hi := (GapBlock.hiSet d g r₀).max' ⟨r₀, GapBlock.self_mem_hiSet d g r₀⟩
  have hlo : lo ∈ GapBlock.loSet d g r₀ := min'_mem _ _
  have hhi : hi ∈ GapBlock.hiSet d g r₀ := max'_mem _ _
  { lo := lo
    hi := hi
    lo_le := (GapBlock.mem_loSet.1 hlo).1
    le_hi := (GapBlock.mem_hiSet.1 hhi).1
    gap_le := by
      intro r s h1 h2 h3
      by_cases hs : s ≤ r₀
      · exact (GapBlock.mem_loSet.1 hlo).2 r s h1 h3 hs
      · refine (GapBlock.mem_hiSet.1 hhi).2 r s ?_ h3 h2
        rw [not_le, Fin.lt_def] at hs; rw [Fin.le_iff_val_le_val]; omega
    gap_lo := by
      intro r hr
      have hrlo : r < lo := by rw [Fin.lt_def]; omega
      have hnot : r ∉ GapBlock.loSet d g r₀ := fun hm => absurd (min'_le _ r hm) (not_le.2 hrlo)
      rw [GapBlock.mem_loSet] at hnot
      push Not at hnot
      obtain ⟨r', s', h1, h2, h3, h4⟩ := hnot (le_trans hrlo.le (GapBlock.mem_loSet.1 hlo).1)
      by_cases hr' : lo ≤ r'
      · exact absurd ((GapBlock.mem_loSet.1 hlo).2 r' s' hr' h2 h3) (not_le.2 h4)
      · rw [not_le, Fin.lt_def] at hr'
        rw [Fin.le_iff_val_le_val] at h1
        have e1 : r' = r := Fin.ext (by omega)
        have e2 : s' = lo := Fin.ext (by omega)
        rw [e1, e2] at h4; exact h4
    gap_hi := by
      intro s hs
      have hshi : hi < s := by rw [Fin.lt_def]; omega
      have hnot : s ∉ GapBlock.hiSet d g r₀ := fun hm => absurd (le_max' _ s hm) (not_le.2 hshi)
      rw [GapBlock.mem_hiSet] at hnot
      push Not at hnot
      obtain ⟨r', s', h1, h2, h3, h4⟩ := hnot (le_trans (GapBlock.mem_hiSet.1 hhi).1 hshi.le)
      by_cases hs' : s' ≤ hi
      · exact absurd ((GapBlock.mem_hiSet.1 hhi).2 r' s' h1 h2 hs') (not_le.2 h4)
      · rw [not_le, Fin.lt_def] at hs'
        rw [Fin.le_iff_val_le_val] at h3
        have e1 : r' = hi := Fin.ext (by omega)
        have e2 : s' = s := Fin.ext (by omega)
        rw [e1, e2] at h4; exact h4 }

namespace GapBlock

variable {d : Fin p → ℝ} {g : ℝ} {r₀ : Fin p} (B : GapBlock d g r₀)

/-- Inside the block, the sequence rises by at most `g` per rank. -/
theorem sub_le_mul (n : ℕ) :
    ∀ r s : Fin p, B.lo ≤ r → s ≤ B.hi → (s : ℕ) = r + n → d s - d r ≤ n * g := by
  induction n with
  | zero =>
    intro r s _ _ h
    have : s = r := Fin.ext (by omega)
    subst this; simp
  | succ n ih =>
    intro r s h1 h2 h3
    have hs' : (s : ℕ) - 1 < p := by omega
    set s' : Fin p := ⟨(s : ℕ) - 1, hs'⟩
    have hs'hi : s' ≤ B.hi := by
      rw [Fin.le_iff_val_le_val] at h2 ⊢; simp only [s']; omega
    have hlos' : B.lo ≤ s' := by
      rw [Fin.le_iff_val_le_val] at h1 ⊢; simp only [s']; omega
    have e1 := ih r s' h1 hs'hi (by simp only [s']; omega)
    have e2 := B.gap_le s' s hlos' h2 (by simp only [s']; omega)
    push_cast; linarith

/-- The width of the block is at most `(hi - lo) g`. -/
theorem width_le : d B.hi - d B.lo ≤ ((B.hi : ℝ) - B.lo) * g := by
  have h := B.sub_le_mul ((B.hi : ℕ) - B.lo) B.lo B.hi le_rfl le_rfl
    (by have := B.lo_le.trans B.le_hi; rw [Fin.le_iff_val_le_val] at this; omega)
  have hle : (B.lo : ℕ) ≤ B.hi := by have := B.lo_le.trans B.le_hi; exact this
  rwa [Nat.cast_sub hle] at h

/-- The width of the block is less than `pg`. -/
theorem width_lt (hg : 0 < g) : d B.hi - d B.lo < p * g := by
  have h1 := B.width_le
  have h2 : ((B.hi : ℝ) - B.lo) < p := by
    have := B.hi.isLt
    have h3 : (B.hi : ℝ) < p := by exact_mod_cast this
    linarith [(Nat.cast_nonneg (B.lo : ℕ) : (0 : ℝ) ≤ B.lo)]
  nlinarith

variable (hd : Monotone d)
include hd

/-- Two members of the block differ by less than `pg`. -/
theorem abs_sub_lt (hg : 0 < g) {r s : Fin p} (hr : B.lo ≤ r ∧ r ≤ B.hi)
    (hs : B.lo ≤ s ∧ s ≤ B.hi) : |d r - d s| < p * g := by
  have := B.width_lt hg
  have := hd hr.1; have := hd hr.2; have := hd hs.1; have := hd hs.2
  rw [abs_lt]; constructor <;> linarith

/-- The members of the block have magnitude at most `e + pg` when the value at `r₀` has
magnitude at most `e`. -/
theorem abs_le_of_mem (hg : 0 < g) {e : ℝ} (h₀ : |d r₀| ≤ e) {r : Fin p}
    (hr : B.lo ≤ r ∧ r ≤ B.hi) : |d r| ≤ e + p * g := by
  have := B.abs_sub_lt hd hg hr ⟨B.lo_le, B.le_hi⟩
  have := abs_sub_abs_le_abs_sub (d r) (d r₀)
  linarith

/-- Ranks below the block are more than `g` below its lower end. -/
theorem lt_of_lt_lo {r : Fin p} (hr : r < B.lo) : d r < d B.lo - g := by
  have hlo : (B.lo : ℕ) - 1 < p := by omega
  set r' : Fin p := ⟨(B.lo : ℕ) - 1, hlo⟩
  have h1 : d r ≤ d r' := hd (by rw [Fin.lt_def] at hr; rw [Fin.le_iff_val_le_val]; simp only [r']; omega)
  have h2 := B.gap_lo r' (by rw [Fin.lt_def] at hr; simp only [r']; omega)
  linarith

/-- Ranks above the block are more than `g` above its upper end. -/
theorem lt_of_hi_lt {s : Fin p} (hs : B.hi < s) : d B.hi + g < d s := by
  have hhi : (B.hi : ℕ) + 1 < p := by rw [Fin.lt_def] at hs; omega
  set s' : Fin p := ⟨(B.hi : ℕ) + 1, hhi⟩
  have h1 : d s' ≤ d s := hd (by rw [Fin.lt_def] at hs; rw [Fin.le_iff_val_le_val]; simp only [s']; omega)
  have h2 := B.gap_hi s' rfl
  linarith

omit hd in
/-- At most `lo + (p - 1 - hi)` distinct ranks lie outside the block. -/
theorem card_outside {u : ℕ} (e : Fin u → Fin p) (he : Function.Injective e)
    (hout : ∀ t, e t < B.lo ∨ B.hi < e t) : u ≤ B.lo + (p - 1 - B.hi) := by
  let f : Fin u → Fin (B.lo + (p - 1 - B.hi)) := fun t =>
    ⟨if (e t : ℕ) < B.lo then e t else (e t : ℕ) - B.hi - 1 + B.lo, by
      have h1 := hout t; have h2 := (e t).isLt
      rw [Fin.lt_def, Fin.lt_def] at h1
      split_ifs <;> omega⟩
  have hf : Function.Injective f := by
    intro t t' h
    apply he
    have h1 := hout t; have h2 := hout t'
    rw [Fin.lt_def, Fin.lt_def] at h1 h2
    simp only [f, Fin.mk.injEq] at h
    apply Fin.ext
    split_ifs at h <;> omega
  simpa using Fintype.card_le_of_injective f hf

end GapBlock

end GapBlock

/-! ### Counting ranks -/

section Counting

variable {p : ℕ}

theorem card_fin_Ico (x y : ℕ) (hy : y ≤ p) :
    #(univ.filter fun r : Fin p => x ≤ (r : ℕ) ∧ (r : ℕ) < y) = y - x := by
  have h : (univ.filter fun r : Fin p => x ≤ (r : ℕ) ∧ (r : ℕ) < y).map Fin.valEmbedding
      = Ico x y := by
    ext n
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact hr
    · intro hn; exact ⟨⟨n, by omega⟩, hn, rfl⟩
  rw [← card_map, h, Nat.card_Ico]

theorem card_perm_filter (σ : Equiv.Perm (Fin p)) (P : Fin p → Prop) [DecidablePred P] :
    #(univ.filter fun i => P (σ i)) = #(univ.filter P) :=
  card_equiv σ (by simp)

end Counting

/-! ## The first piece sets the division -/

/-- The sorted order of the premiums and the maximal block around rank `⌈p/2⌉` with all
successive gaps at most `g`. -/
structure Division {p m u : ℕ} (A : Attempt p m u) where
  perm : Equiv.Perm (Fin p)
  mono : Monotone (A.prem ∘ perm)
  blk : GapBlock (A.prem ∘ perm) A.g (midRank p A.hp)

/-- The division obtained from the canonical sorting permutation and the maximal block. -/
def Attempt.division {p m u : ℕ} (A : Attempt p m u) : Division A :=
  ⟨Tuple.sort A.prem, Tuple.monotone_sort _, GapBlock.canonical _ _ _⟩

namespace Division

variable {p m u : ℕ} {A : Attempt p m u} (V : Division A)

/-- The rank of buyer `i` in sorted premium order. -/
def pos (i : Fin p) : Fin p := V.perm.symm i

/-- The premium at rank `r`. -/
def d (r : Fin p) : ℝ := A.prem (V.perm r)

theorem d_mono : Monotone V.d := V.mono

theorem prem_eq (i : Fin p) : A.prem i = V.d (V.pos i) := by simp [d, pos]

/-- The lower end of the block. -/
def lo : Fin p := V.blk.lo

/-- The upper end of the block. -/
def hi : Fin p := V.blk.hi

/-- The number `a` of buyers above the block. -/
def a : ℕ := p - 1 - V.hi

/-- The number `b` of buyers below the block. -/
def b : ℕ := V.lo

/-- Buyer `i` lies in the block. -/
def InBlock (i : Fin p) : Prop := V.lo ≤ V.pos i ∧ V.pos i ≤ V.hi

instance : DecidablePred V.InBlock := fun i => by unfold InBlock; infer_instance

theorem lo_le_hi : (V.lo : ℕ) ≤ V.hi := V.blk.lo_le.trans V.blk.le_hi

/-- The width of the block, `d_hi - d_lo ≤ (hi - lo) g < pg`. -/
theorem width_le : V.d V.hi - V.d V.lo ≤ ((V.hi : ℝ) - V.lo) * A.g := V.blk.width_le

theorem width_lt : V.d V.hi - V.d V.lo < p * A.g := V.blk.width_lt A.g_pos

/-- The premiums in the block have magnitude at most `2η + pg ≤ 3η`. -/
theorem abs_d_le {r : Fin p} (hr : V.lo ≤ r ∧ r ≤ V.hi) :
    |V.d r| ≤ 2 * A.eta + p * A.g :=
  V.blk.abs_le_of_mem V.mono A.g_pos (A.abs_prem_mid V.perm V.mono) hr

theorem abs_d_le_three {r : Fin p} (hr : V.lo ≤ r ∧ r ≤ V.hi) : |V.d r| ≤ 3 * A.eta := by
  linarith [V.abs_d_le hr, A.pg_le]

theorem abs_d_lo : |V.d V.lo| ≤ 3 * A.eta := V.abs_d_le_three ⟨le_rfl, V.lo_le_hi⟩

theorem abs_d_hi : |V.d V.hi| ≤ 3 * A.eta := V.abs_d_le_three ⟨V.lo_le_hi, le_rfl⟩

/-- The block contains at most one member of each designated pair. -/
theorem not_both_inBlock (t : Fin u) :
    ¬ (V.InBlock (A.pairs.pa t) ∧ V.InBlock (A.pairs.pb t)) := by
  rintro ⟨ha, hb⟩
  have h1 := V.blk.abs_sub_lt V.mono A.g_pos ha hb
  have h2 := A.prem_sep t
  rw [V.prem_eq, V.prem_eq] at h2
  exact absurd h1 (not_lt.2 h2.le)

theorem b_le_half : V.b ≤ p / 2 :=
  le_trans (V.blk.lo_le : (V.lo : ℕ) ≤ midRank p A.hp) (midRank_le_half A.hp)

theorem a_le_half : V.a ≤ p / 2 := by
  have h1 : (midRank p A.hp : ℕ) ≤ V.hi := V.blk.le_hi
  have h2 := sub_midRank_le_half A.hp
  unfold a; omega

theorem two_mul_a_le : 2 * V.a ≤ p := by have := V.a_le_half; omega

theorem two_mul_b_le : 2 * V.b ≤ p := by have := V.b_le_half; omega

theorem a_le_half_real : (V.a : ℝ) ≤ p / 2 := by
  have : ((2 * V.a : ℕ) : ℝ) ≤ p := by exact_mod_cast V.two_mul_a_le
  push_cast at this; linarith

theorem b_le_half_real : (V.b : ℝ) ≤ p / 2 := by
  have : ((2 * V.b : ℕ) : ℝ) ≤ p := by exact_mod_cast V.two_mul_b_le
  push_cast at this; linarith

/-- The block is nonempty, so `a + b < p`. -/
theorem a_add_b_lt : V.a + V.b < p := by
  have := V.lo_le_hi; have := V.hi.isLt; unfold a b; omega

/-- Each designated pair has a member outside the block, so `u ≤ a + b`. -/
theorem u_le : u ≤ V.a + V.b := by
  classical
  let e : Fin u → Fin p := fun t =>
    if V.InBlock (A.pairs.pa t) then A.pairs.pb t else A.pairs.pa t
  have hout : ∀ t, ¬ V.InBlock (e t) := by
    intro t; by_cases h : V.InBlock (A.pairs.pa t)
    · simp only [e, h, ite_true]; exact fun h' => V.not_both_inBlock t ⟨h, h'⟩
    · simp [e, h]
  have he : Function.Injective e := by
    intro t t' h
    simp only [e] at h
    split_ifs at h
    · exact A.pairs.pb_inj h
    · exact absurd h.symm (A.pairs.disjoint t' t)
    · exact absurd h (A.pairs.disjoint t t')
    · exact A.pairs.pa_inj h
  have := V.blk.card_outside (fun t => V.pos (e t)) (V.perm.symm.injective.comp he) (by
    intro t
    have h := hout t
    unfold InBlock at h
    simp only [lo, hi] at h
    rw [Fin.lt_def, Fin.lt_def]
    rw [Fin.le_def, Fin.le_def] at h
    omega)
  unfold a b lo hi; omega

/-! ### The price shift and the first piece -/

/-- The price shift `c`, set by the gap on the side with more buyers. -/
def c : ℝ := if V.b ≤ V.a then V.d V.hi + A.g / 2 else V.d V.lo - A.g / 2

/-- The first `tF` ranks take their `Y` piece, the others their `X` piece. -/
def tF : ℕ := if V.b ≤ V.a then (V.hi : ℕ) + 1 else V.lo

/-- The family of buyer `i`'s first piece. -/
def firstFam (i : Fin p) : Fam := if (V.pos i : ℕ) < V.tF then .Y else .X

/-- Buyer `i`'s first piece is her assigned copy of her first family. -/
def firstCopy (i : Fin p) : Fin p := A.M (V.firstFam i) i

/-- The shift added to the prices of a family. -/
def shift : Fam → ℝ
  | .X => V.c
  | .Y => 0

/-- The adjusted prices: `c` is added to every `X` price. -/
def adjPrice (F : Fam) (j : Fin p) : ℝ := A.price F j + V.shift F

theorem adjPrice_X (j : Fin p) : V.adjPrice .X j = A.priceX j + V.c := rfl

theorem adjPrice_Y (j : Fin p) : V.adjPrice .Y j = A.priceY j := by simp [adjPrice, shift, Attempt.price]

/-- Buyer `i`'s value of buyer `i'`'s first piece. -/
def firstVal (i i' : Fin p) : ℝ := A.raw (V.firstFam i') i (V.firstCopy i')

/-- The adjusted price of buyer `i'`'s first piece. -/
def firstAdj (i' : Fin p) : ℝ := V.adjPrice (V.firstFam i') (V.firstCopy i')

theorem tF_le : V.tF ≤ p := by
  have := V.hi.isLt; have := V.lo.isLt; unfold tF; split_ifs <;> omega

theorem firstFam_eq_Y_iff (i : Fin p) : V.firstFam i = .Y ↔ (V.pos i : ℕ) < V.tF := by
  unfold firstFam; split_ifs with h <;> simp [h]

theorem firstFam_eq_X_iff (i : Fin p) : V.firstFam i = .X ↔ V.tF ≤ (V.pos i : ℕ) := by
  unfold firstFam; split_ifs with h <;> simp [h]; omega

/-- `|c| ≤ 3η + g/2`. -/
theorem abs_c_le : |V.c| ≤ 3 * A.eta + A.g / 2 := by
  have hg := A.g_pos
  unfold c; split_ifs
  · have := abs_le.1 V.abs_d_hi; rw [abs_le]; constructor <;> linarith
  · have := abs_le.1 V.abs_d_lo; rw [abs_le]; constructor <;> linarith

/-- `|c| ≤ 4η`, allowing negative adjustments. -/
theorem abs_c_le_four : |V.c| ≤ 4 * A.eta := by
  linarith [V.abs_c_le, A.g_le_eta, A.g_pos]

/-- The buyers taking an `X` piece have premium at least `c + g/2`. -/
theorem prem_ge_of_X {i : Fin p} (h : V.firstFam i = .X) : V.c + A.g / 2 ≤ A.prem i := by
  rw [firstFam_eq_X_iff] at h
  rw [V.prem_eq]
  unfold c; unfold tF at h; split_ifs at h ⊢ with hab
  · have := V.blk.lt_of_hi_lt V.mono (s := V.pos i) (by rw [Fin.lt_def]; exact h)
    simp only [d, hi, Function.comp_apply] at this ⊢; linarith
  · have := V.d_mono (show V.lo ≤ V.pos i from h)
    linarith

/-- The buyers taking a `Y` piece have premium at most `c - g/2`. -/
theorem prem_le_of_Y {i : Fin p} (h : V.firstFam i = .Y) : A.prem i ≤ V.c - A.g / 2 := by
  rw [firstFam_eq_Y_iff] at h
  rw [V.prem_eq]
  unfold c; unfold tF at h; split_ifs at h ⊢ with hab
  · have := V.d_mono (show V.pos i ≤ V.hi by rw [Fin.le_def]; omega)
    linarith
  · have := V.blk.lt_of_lt_lo V.mono (r := V.pos i) (by rw [Fin.lt_def]; exact h)
    simp only [d, lo, Function.comp_apply] at this ⊢; linarith

/-- At the adjusted prices, buyer `i`'s net value of any copy of `F` is at most her best net
value in `F` minus the shift of `F`. -/
theorem net_sub_shift (F : Fam) (i j : Fin p) :
    A.raw F i j - V.adjPrice F j ≤ A.net F i - V.shift F := by
  have := A.net_le F i j; unfold adjPrice; linarith

/-- Every buyer takes a net favorite within her family at the adjusted prices. -/
theorem net_favorite (F : Fam) (i j : Fin p) :
    A.raw F i j - V.adjPrice F j ≤ A.raw F i (A.M F i) - V.adjPrice F (A.M F i) := by
  have := A.net_le F i j; unfold adjPrice; unfold Attempt.net SubtractivePrices.bestNet at this
  linarith

theorem firstVal_sub_firstAdj (i : Fin p) :
    V.firstVal i i - V.firstAdj i = A.net (V.firstFam i) i - V.shift (V.firstFam i) := by
  unfold firstVal firstAdj adjPrice firstCopy Attempt.net SubtractivePrices.bestNet; ring

/-- **The first piece sets the division.** Every buyer has net advantage at least `g/2` over
every piece of the other family. -/
theorem first_adv (i : Fin p) {F : Fam} (hF : F ≠ V.firstFam i) (j : Fin p) :
    A.raw F i j - V.adjPrice F j + A.g / 2 ≤ V.firstVal i i - V.firstAdj i := by
  rw [V.firstVal_sub_firstAdj]
  have h1 := V.net_sub_shift F i j
  cases hfi : V.firstFam i <;> cases F <;> simp only [hfi, ne_eq, not_true_eq_false] at hF
  · have := V.prem_ge_of_X hfi
    simp only [shift, Attempt.prem] at h1 this ⊢; linarith
  · have := V.prem_le_of_Y hfi
    simp only [shift, Attempt.prem] at h1 this ⊢; linarith

/-- The first pieces are supported by the adjusted prices: buyer `i` prefers her own first
piece at net value to every other buyer's, by at least `g/2` across the two families. -/
theorem first_support (i i' : Fin p) :
    V.firstVal i i' - V.firstAdj i'
        + (if V.firstFam i' = V.firstFam i then 0 else A.g / 2)
      ≤ V.firstVal i i - V.firstAdj i := by
  split_ifs with h
  · rw [V.firstVal_sub_firstAdj, ← h]
    have := V.net_sub_shift (V.firstFam i') i (V.firstCopy i')
    unfold firstVal firstAdj; linarith
  · exact V.first_adv i h (V.firstCopy i')

theorem adjPrice_mem (F : Fam) (j : Fin p) :
    V.shift F ≤ V.adjPrice F j ∧ V.adjPrice F j ≤ 2 * A.eta + V.shift F := by
  unfold adjPrice
  exact ⟨by linarith [A.price_nonneg F j], by linarith [A.price_le F j]⟩

/-- Within a family the adjusted prices have range at most `2η`. -/
theorem adjPrice_sub_le_same (F : Fam) (j j' : Fin p) :
    V.adjPrice F j - V.adjPrice F j' ≤ 2 * A.eta := by
  linarith [V.adjPrice_mem F j, V.adjPrice_mem F j']

/-- All adjusted prices together have range at most `2η + |c|`. -/
theorem adjPrice_sub_le (F F' : Fam) (j j' : Fin p) :
    V.adjPrice F j - V.adjPrice F' j' ≤ 2 * A.eta + |V.c| := by
  have h1 := V.adjPrice_mem F j; have h2 := V.adjPrice_mem F' j'
  have h3 := le_abs_self V.c; have h4 := neg_abs_le V.c
  cases F <;> cases F' <;> simp only [shift] at h1 h2 <;> linarith

/-- All adjusted prices together have range at most `6η`. -/
theorem adjPrice_sub_le_six (F F' : Fam) (j j' : Fin p) :
    V.adjPrice F j - V.adjPrice F' j' ≤ 6 * A.eta := by
  linarith [V.adjPrice_sub_le F F' j j', V.abs_c_le_four]

theorem firstAdj_sub_le (i i' : Fin p) : V.firstAdj i - V.firstAdj i' ≤ 2 * A.eta + |V.c| :=
  V.adjPrice_sub_le _ _ _ _

/-! ### The two sides of the division -/

theorem card_pos_Ico (x y : ℕ) (hy : y ≤ p) :
    #(univ.filter fun i => x ≤ (V.pos i : ℕ) ∧ (V.pos i : ℕ) < y) = y - x :=
  (card_perm_filter V.perm.symm (fun r : Fin p => x ≤ (r : ℕ) ∧ (r : ℕ) < y)).trans
    (card_fin_Ico x y hy)

theorem card_pos_lt (t : ℕ) (ht : t ≤ p) :
    #(univ.filter fun i => (V.pos i : ℕ) < t) = t := by
  simpa using V.card_pos_Ico 0 t ht

theorem card_pos_ge (t : ℕ) :
    #(univ.filter fun i => t ≤ (V.pos i : ℕ)) = p - t := by
  have := V.card_pos_Ico t p le_rfl
  simpa [(V.pos _).isLt] using this

theorem card_firstY : #(univ.filter fun i => V.firstFam i = .Y) = V.tF := by
  simp only [firstFam_eq_Y_iff]; exact V.card_pos_lt _ V.tF_le

theorem card_firstX : #(univ.filter fun i => V.firstFam i = .X) = p - V.tF := by
  simp only [firstFam_eq_X_iff]; exact V.card_pos_ge _

/-- Both sides of the division contain at least `max a b` buyers. -/
theorem max_le_card_first (F : Fam) :
    max V.a V.b ≤ #(univ.filter fun i => V.firstFam i = F) := by
  have h1 := V.two_mul_a_le; have h2 := V.two_mul_b_le; have h3 := V.hi.isLt
  cases F
  · rw [card_firstX]; unfold tF a b at *; split_ifs <;> omega
  · rw [card_firstY]; unfold tF a b at *; split_ifs <;> omega

/-- `max a b ≥ u/2`. -/
theorem u_le_two_max : u ≤ 2 * max V.a V.b := by have := V.u_le; omega

/-- **Balanced split.** If at most `s` positive buyers lie outside `C` and `u > 8(s+1)`, then
both sides contain more than `3u/8`, hence at least `4`, buyers of `C`. -/
theorem sides_in_C (C : Finset (Fin p)) (s : ℕ) (hs : #(univ \ C) ≤ s) (hu : 8 * (s + 1) < u)
    (F : Fam) :
    (3 * u : ℝ) / 8 < #((univ.filter fun i => V.firstFam i = F) ∩ C) ∧
      4 ≤ #((univ.filter fun i => V.firstFam i = F) ∩ C) := by
  set S := univ.filter fun i => V.firstFam i = F
  have h1 : #S ≤ #(S ∩ C) + #(univ \ C) := by
    calc #S ≤ #((S ∩ C) ∪ (univ \ C)) := card_le_card (fun i hi => by
            by_cases hc : i ∈ C
            · exact mem_union_left _ (mem_inter.2 ⟨hi, hc⟩)
            · exact mem_union_right _ (mem_sdiff.2 ⟨mem_univ _, hc⟩))
      _ ≤ _ := card_union_le _ _
  have h2 : max V.a V.b ≤ #S := V.max_le_card_first F
  have h3 := V.u_le_two_max
  have h4 : 3 * u < 8 * #(S ∩ C) := by omega
  refine ⟨?_, by omega⟩
  have : ((3 * u : ℕ) : ℝ) < ((8 * #(S ∩ C) : ℕ) : ℝ) := by exact_mod_cast h4
  push_cast at this; linarith

/-! ## The second piece moves with the base -/

/-- The first `tS` ranks receive a second `Y`, the others a second `X`. -/
def tS : ℕ := if V.b ≤ V.a then V.a else p - V.b

/-- The family of buyer `i`'s second piece. -/
def secFam (i : Fin p) : Fam := if (V.pos i : ℕ) < V.tS then .Y else .X

theorem lo_le_tS : (V.lo : ℕ) ≤ V.tS := by
  have := V.two_mul_b_le; unfold tS b at *; split_ifs <;> omega

theorem tS_le_hi : V.tS ≤ (V.hi : ℕ) + 1 := by
  have := V.two_mul_a_le; have := V.hi.isLt; unfold tS a b at *; split_ifs <;> omega

/-- The first and second `Y` pieces together use exactly the `p` copies of `Y`. -/
theorem tF_add_tS : V.tF + V.tS = p := by
  have := V.hi.isLt; have := V.a_add_b_lt; unfold tF tS a b at *; split_ifs <;> omega

theorem secFam_eq_Y_iff (i : Fin p) : V.secFam i = .Y ↔ (V.pos i : ℕ) < V.tS := by
  unfold secFam; split_ifs with h <;> simp [h]

theorem secFam_eq_X_iff (i : Fin p) : V.secFam i = .X ↔ V.tS ≤ (V.pos i : ℕ) := by
  unfold secFam; split_ifs with h <;> simp [h]; omega

/-- Everyone above the block gets a second `X`. -/
theorem secFam_of_hi_lt {i : Fin p} (h : V.hi < V.pos i) : V.secFam i = .X := by
  rw [secFam_eq_X_iff]; have := V.tS_le_hi; rw [Fin.lt_def] at h; omega

/-- Everyone below the block gets a second `Y`. -/
theorem secFam_of_lt_lo {i : Fin p} (h : V.pos i < V.lo) : V.secFam i = .Y := by
  rw [secFam_eq_Y_iff]; have := V.lo_le_tS; rw [Fin.lt_def] at h; omega

theorem card_secY : #(univ.filter fun i => V.secFam i = .Y) = V.tS := by
  simp only [secFam_eq_Y_iff]; exact V.card_pos_lt _ (by have := V.tF_add_tS; omega)

theorem card_secX : #(univ.filter fun i => V.secFam i = .X) = p - V.tS := by
  simp only [secFam_eq_X_iff]; exact V.card_pos_ge _

/-- **Exact supply.** For each family, the first and second pieces together use exactly its
`p` copies. -/
theorem supply (F : Fam) :
    #(univ.filter fun i => V.firstFam i = F) + #(univ.filter fun i => V.secFam i = F) = p := by
  have := V.tF_add_tS
  cases F
  · rw [card_firstX, card_secX]; omega
  · rw [card_firstY, card_secY]; omega

/-- The block receives `p - 2a` second `X` pieces when `a ≥ b`, and `b - a` when `b > a`. -/
theorem card_block_secX :
    #(univ.filter fun i => V.InBlock i ∧ V.secFam i = .X)
      = if V.b ≤ V.a then p - 2 * V.a else V.b - V.a := by
  have h : (univ.filter fun i => V.InBlock i ∧ V.secFam i = .X)
      = univ.filter fun i => V.tS ≤ (V.pos i : ℕ) ∧ (V.pos i : ℕ) < (V.hi : ℕ) + 1 := by
    ext i
    simp only [mem_filter, mem_univ, true_and, InBlock, secFam_eq_X_iff, Fin.le_def]
    have := V.lo_le_tS; omega
  rw [h, V.card_pos_Ico _ _ (by have := V.hi.isLt; omega)]
  have := V.hi.isLt; have := V.two_mul_a_le
  unfold tS a b at *; split_ifs <;> omega

/-- The block receives `a - b` second `Y` pieces when `a ≥ b`, and `p - 2b` when `b > a`. -/
theorem card_block_secY :
    #(univ.filter fun i => V.InBlock i ∧ V.secFam i = .Y)
      = if V.b ≤ V.a then V.a - V.b else p - 2 * V.b := by
  have h : (univ.filter fun i => V.InBlock i ∧ V.secFam i = .Y)
      = univ.filter fun i => (V.lo : ℕ) ≤ (V.pos i : ℕ) ∧ (V.pos i : ℕ) < V.tS := by
    ext i
    simp only [mem_filter, mem_univ, true_and, InBlock, secFam_eq_Y_iff, Fin.le_def]
    have := V.tS_le_hi; omega
  rw [h, V.card_pos_Ico _ _ (by have := V.tF_add_tS; omega)]
  have := V.hi.isLt; have := V.two_mul_b_le
  unfold tS a b at *; split_ifs <;> omega

/-- **The supply matches exactly.** There is an assignment of second copies such that every one
of the `2p` option pieces goes to exactly one buyer, as her first or her second piece. -/
theorem exists_secCopy : ∃ secCopy : Fin p → Fin p,
    Function.Bijective (Sum.elim (fun i => (V.firstFam i, V.firstCopy i))
      (fun i => (V.secFam i, secCopy i))) := by
  classical
  -- the copies of `F` left unused by the first pieces
  let U : Fam → Finset (Fin p) := fun F => univ.filter fun j => V.firstFam ((A.M F).symm j) ≠ F
  -- the buyers whose second piece comes from `F`
  let B : Fam → Finset (Fin p) := fun F => univ.filter fun i => V.secFam i = F
  have hU : ∀ F, #(U F) = #(univ.filter fun i => V.firstFam i ≠ F) := fun F =>
    card_perm_filter (A.M F).symm (fun i => V.firstFam i ≠ F)
  have hne : ∀ F i, V.firstFam i ≠ F ↔ V.firstFam i = (match F with | .X => .Y | .Y => .X) := by
    intro F i; cases F <;> cases V.firstFam i <;> simp
  have hcard : ∀ F, #(B F) = #(U F) := by
    intro F; rw [hU]
    have := V.card_firstX; have := V.card_firstY; have := V.card_secX; have := V.card_secY
    have := V.tF_add_tS; have := V.tF_le
    cases F <;> simp only [B, hne] <;> omega
  let eX : B .X ≃ U .X := Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hcard])
  let eY : B .Y ≃ U .Y := Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hcard])
  let sec : Fin p → Fin p := fun i =>
    if h : V.secFam i = .X then (eX ⟨i, by simp [B, h]⟩ : Fin p)
    else (eY ⟨i, by simp only [B, mem_filter, mem_univ, true_and]; cases hs : V.secFam i <;>
      simp_all⟩ : Fin p)
  have hsecU : ∀ i, sec i ∈ U (V.secFam i) := by
    intro i; simp only [sec]
    split_ifs with h
    · have e : U (V.secFam i) = U .X := by rw [h]
      rw [e]; exact (eX _).2
    · have h' : V.secFam i = .Y := by cases hs : V.secFam i <;> simp_all
      have e : U (V.secFam i) = U .Y := by rw [h']
      rw [e]; exact (eY _).2
  refine ⟨sec, ?_⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Fam.card]; ring⟩
  have hfirst : ∀ i i', (V.firstFam i, V.firstCopy i) ≠ (V.secFam i', sec i') := by
    intro i i' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have := hsecU i'
    rw [← h1, ← h2] at this
    simp [U, firstCopy] at this
  rintro (i | i) (i' | i') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    unfold firstCopy at h2; rw [h1] at h2
    rw [(A.M _).injective h2]
  · exact absurd h (hfirst i i')
  · exact absurd h.symm (hfirst i' i)
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [sec] at h2
    congr 1
    split_ifs at h2 with ha hb hb
    · have := eX.injective (Subtype.ext h2); simpa using this
    · exact absurd (h1 ▸ ha) hb
    · exact absurd (h1.symm ▸ hb) ha
    · have := eY.injective (Subtype.ext h2); simpa using this

/-- At the original prices, the family assigned for the second piece loses at most `3η` in net
value, by the block bound and monotonicity outside it. -/
theorem net_le_net_sec (i : Fin p) (F : Fam) :
    A.net F i ≤ A.net (V.secFam i) i + 3 * A.eta := by
  have he := A.eta_nonneg
  have hp := V.prem_eq i
  unfold Attempt.prem at hp
  cases hs : V.secFam i <;> cases F
  · linarith
  · rw [secFam_eq_X_iff] at hs
    have h1 : V.d V.lo ≤ V.d (V.pos i) :=
      V.d_mono (show V.lo ≤ V.pos i by rw [Fin.le_def]; have := V.lo_le_tS; omega)
    have h2 := (abs_le.1 V.abs_d_lo).1
    linarith
  · rw [secFam_eq_Y_iff] at hs
    have h1 : V.d (V.pos i) ≤ V.d V.hi :=
      V.d_mono (show V.pos i ≤ V.hi by rw [Fin.le_def]; have := V.tS_le_hi; omega)
    have h2 := (abs_le.1 V.abs_d_hi).2
    linarith
  · linarith

/-- **Raw shortfall on the second piece.** Every copy of either family is worth at most `7η`
more to buyer `i` than any copy of her second family. -/
theorem sec_shortfall (i j : Fin p) (F : Fam) (j' : Fin p) :
    A.raw F i j' - A.raw (V.secFam i) i j ≤ 7 * A.eta := by
  have h1 := A.raw_le_net F i j'
  have h2 := V.net_le_net_sec i F
  have h3 := A.net_le_raw (V.secFam i) i j
  linarith

end Division

/-! ### Attaching the second pieces to the base labels -/

/-- The labels before the second division. Label `j : Fin p` is the base label of positive buyer
`j`, i.e., her label under the current matching. The type `N` indexes the null labels, frozen in
the terminal null group. `grp` assigns the positive buyers, together with their labels, to the
positive groups. A successful attempt leaves within-group shortfalls at most `2η` and outside
margins at least `20γ - 2η`. -/
structure BaseLabels (p : ℕ) (ι N : Type*) (eta gam : ℝ) where
  grp : Fin p → ι
  isOpen : Fin p → Fin p → Prop
  isOpenNull : Fin p → N → Prop
  base : Fin p → Fin p → ℝ
  baseNull : Fin p → N → ℝ
  open_self : ∀ i, isOpen i i
  short : ∀ i j, isOpen i j → grp j = grp i → base i j - base i i ≤ 2 * eta
  margin : ∀ i j, isOpen i j → grp j ≠ grp i → base i j ≤ base i i - (20 * gam - 2 * eta)
  marginNull : ∀ i n, isOpenNull i n → baseNull i n ≤ base i i - (20 * gam - 2 * eta)

/-- The labels of group `C`. -/
def BaseLabels.labelsIn {p : ℕ} {ι N : Type*} [DecidableEq ι] {eta gam : ℝ}
    (Lb : BaseLabels p ι N eta gam) (C : ι) : Finset (Fin p) :=
  univ.filter fun j => Lb.grp j = C

namespace Division

variable {p m u : ℕ} {A : Attempt p m u} (V : Division A) {ι N : Type*} {gam : ℝ}

/-- Buyer `i`'s value of the second piece attached to label `j`, the second piece of `j`'s
current holder. -/
def secVal (secCopy : Fin p → Fin p) (i j : Fin p) : ℝ := A.raw (V.secFam j) i (secCopy j)

/-- Buyer `i`'s value of the augmented base label `j`. -/
def augVal (Lb : BaseLabels p ι N A.eta gam) (secCopy : Fin p → Fin p) (i j : Fin p) : ℝ :=
  Lb.base i j + V.secVal secCopy i j

theorem secVal_sub_le (secCopy : Fin p → Fin p) (i j : Fin p) :
    V.secVal secCopy i j - V.secVal secCopy i i ≤ 7 * A.eta :=
  V.sec_shortfall i (secCopy i) (V.secFam j) (secCopy j)

/-- Before rematching, the augmented bases have within-group shortfalls at most
`2η + 7η = 9η`. -/
theorem aug_short (Lb : BaseLabels p ι N A.eta gam) (secCopy : Fin p → Fin p) {i j : Fin p}
    (ho : Lb.isOpen i j) (hg : Lb.grp j = Lb.grp i) :
    V.augVal Lb secCopy i j - V.augVal Lb secCopy i i ≤ 9 * A.eta := by
  have := Lb.short i j ho hg; have := V.secVal_sub_le secCopy i j
  unfold augVal; linarith

/-- Before rematching, the augmented bases have outside margins at least `20γ - 9η`. -/
theorem aug_margin (Lb : BaseLabels p ι N A.eta gam) (secCopy : Fin p → Fin p) {i j : Fin p}
    (ho : Lb.isOpen i j) (hg : Lb.grp j ≠ Lb.grp i) :
    V.augVal Lb secCopy i j ≤ V.augVal Lb secCopy i i - (20 * gam - 9 * A.eta) := by
  have := Lb.margin i j ho hg; have := V.secVal_sub_le secCopy i j
  unfold augVal; linarith

/-- Null labels receive no option pieces, so their margins also stay at least `20γ - 9η`. -/
theorem aug_marginNull (Lb : BaseLabels p ι N A.eta gam) (secCopy : Fin p → Fin p) {i : Fin p}
    {n : N} (ho : Lb.isOpenNull i n) :
    Lb.baseNull i n ≤ V.augVal Lb secCopy i i - (20 * gam - 9 * A.eta) := by
  have := Lb.marginNull i n ho
  have := A.raw_nonneg (V.secFam i) i (secCopy i)
  have := A.eta_nonneg
  unfold augVal secVal; linarith

end Division

/-- The rematching of the augmented bases inside each positive group by maximum weight. The
second copies `secCopy` realize the exact supply (`Division.exists_secCopy`). The new matching is
`j ↦ σ j` within each group, and `cred` are its least supporting credits. Since the old matching
has augmented shortfalls at most `E = 9η` (`Division.aug_short`), Section 1 bounds the credits of
a group of at most `k` buyers by `9kη`. -/
structure Rematch {p m u : ℕ} {A : Attempt p m u} (V : Division A) {ι N : Type*} {gam : ℝ}
    (Lb : BaseLabels p ι N A.eta gam) (k : ℕ) where
  secCopy : Fin p → Fin p
  secCopy_bij : Function.Bijective (Sum.elim (fun i => (V.firstFam i, V.firstCopy i))
    (fun i => (V.secFam i, secCopy i)))
  σ : Equiv.Perm (Fin p)
  grp_σ : ∀ i, Lb.grp (σ i) = Lb.grp i
  open_σ : ∀ i, Lb.isOpen i (σ i)
  cred : Fin p → ℝ
  cred_nonneg : ∀ j, 0 ≤ cred j
  cred_le : ∀ j, cred j ≤ k * (9 * A.eta)
  support : ∀ i j, Lb.isOpen i j → Lb.grp j = Lb.grp i →
    V.augVal Lb secCopy i j + cred j ≤ V.augVal Lb secCopy i (σ i) + cred (σ i)

namespace Rematch

variable {p m u : ℕ} {A : Attempt p m u} {V : Division A} {ι N : Type*} {gam : ℝ}
  {Lb : BaseLabels p ι N A.eta gam} {k : ℕ} (W : Rematch V Lb k)

/-- Buyer `i`'s value of the augmented base label `j`. -/
def aug (i j : Fin p) : ℝ := V.augVal Lb W.secCopy i j

/-- Buyer `i`'s value of label `j` after its new holder's first piece is attached. -/
def finVal (i j : Fin p) : ℝ := W.aug i j + V.firstVal i (W.σ.symm j)

/-- The combined credit: the rematching credit minus the adjusted price of the first piece. -/
def combCred (j : Fin p) : ℝ := W.cred j - V.firstAdj (W.σ.symm j)

theorem finVal_self (i : Fin p) : W.finVal i (W.σ i) = W.aug i (W.σ i) + V.firstVal i i := by
  simp [finVal]

theorem combCred_self (i : Fin p) : W.combCred (W.σ i) = W.cred (W.σ i) - V.firstAdj i := by
  simp [combCred]

/-- After rematching, the shortfalls on the augmented bases are at most `9kη`. -/
theorem aug_short {i j : Fin p} (ho : Lb.isOpen i j) (hg : Lb.grp j = Lb.grp i) :
    W.aug i j - W.aug i (W.σ i) ≤ k * (9 * A.eta) := by
  have := W.support i j ho hg; have := W.cred_nonneg j; have := W.cred_le (W.σ i)
  unfold aug; linarith

/-- **The two supports add.** Within a positive group the combined credits support the new
matching on the full labels, with the entire `g/2` margin across the two families. -/
theorem supports_add {i j : Fin p} (ho : Lb.isOpen i j) (hg : Lb.grp j = Lb.grp i) :
    W.finVal i j + W.combCred j
        + (if V.firstFam (W.σ.symm j) = V.firstFam i then 0 else A.g / 2)
      ≤ W.finVal i (W.σ i) + W.combCred (W.σ i) := by
  have h1 := W.support i j ho hg
  have h2 := V.first_support i (W.σ.symm j)
  rw [finVal_self, combCred_self]
  unfold finVal combCred aug at *
  linarith

/-- The combined credits have range at most `9kη + 2η + |c|`. -/
theorem combCred_sub_le (j j' : Fin p) :
    W.combCred j - W.combCred j' ≤ k * (9 * A.eta) + (2 * A.eta + |V.c|) := by
  have := W.cred_le j; have := W.cred_nonneg j'
  have := V.firstAdj_sub_le (W.σ.symm j') (W.σ.symm j)
  unfold combCred; linarith

/-- The combined credits have range at most `R = (9k + 6)η`. -/
theorem combCred_sub_le_R (j j' : Fin p) :
    W.combCred j - W.combCred j' ≤ (9 * k + 6) * A.eta := by
  have := W.combCred_sub_le j j'; have := V.abs_c_le_four
  linarith

theorem abs_combCred_sub_le (j j' : Fin p) :
    |W.combCred j - W.combCred j'| ≤ (9 * k + 6) * A.eta := by
  rw [abs_le]; constructor <;> linarith [W.combCred_sub_le_R j j', W.combCred_sub_le_R j' j]

/-- The actual within-group shortfalls are at most `R = (9k + 6)η`. -/
theorem within_short {i j : Fin p} (ho : Lb.isOpen i j) (hg : Lb.grp j = Lb.grp i) :
    W.finVal i j - W.finVal i (W.σ i) ≤ (9 * k + 6) * A.eta := by
  have h1 := W.supports_add ho hg
  have h2 := W.combCred_sub_le_R (W.σ i) j
  have h3 : (0 : ℝ) ≤ (if V.firstFam (W.σ.symm j) = V.firstFam i then 0 else A.g / 2) := by
    split_ifs <;> linarith [A.g_pos]
  linarith

/-- The physical outside margins against labels of other positive groups are at least
`20γ - (9k + 15)η`. -/
theorem outside_margin {i j : Fin p} (ho : Lb.isOpen i j) (hg : Lb.grp j ≠ Lb.grp i) :
    W.finVal i j ≤ W.finVal i (W.σ i) - (20 * gam - (9 * k + 15) * A.eta) := by
  have h1 := W.aug_short (Lb.open_self i) rfl
  have h2 := V.aug_margin Lb W.secCopy ho hg
  have h3 := V.first_support i (W.σ.symm j)
  have h4 := V.firstAdj_sub_le (W.σ.symm j) i
  have h5 := V.abs_c_le_four
  have h6 : (0 : ℝ) ≤ (if V.firstFam (W.σ.symm j) = V.firstFam i then 0 else A.g / 2) := by
    split_ifs <;> linarith [A.g_pos]
  rw [finVal_self]
  unfold finVal aug at *
  linarith

/-- The physical outside margins against null labels are at least `20γ - (9k + 15)η`. -/
theorem outside_marginNull {i : Fin p} {n : N} (ho : Lb.isOpenNull i n) :
    Lb.baseNull i n ≤ W.finVal i (W.σ i) - (20 * gam - (9 * k + 15) * A.eta) := by
  have h1 := W.aug_short (Lb.open_self i) rfl
  have h2 := V.aug_marginNull Lb W.secCopy ho
  have h3 := A.raw_nonneg (V.firstFam i) i (V.firstCopy i)
  have h4 := A.eta_nonneg
  rw [finVal_self]
  unfold Division.firstVal aug at *
  linarith

/-! ### Changing units just once -/

variable [DecidableEq ι]

/-- The least combined credit on the labels of `C`. -/
def credMin (C : ι) (hC : (Lb.labelsIn C).Nonempty) : ℝ := (Lb.labelsIn C).inf' hC W.combCred

/-- The constant child rates on `C`: the credits shifted to minimum zero, divided by `γ`. -/
def childRate (C : ι) (hC : (Lb.labelsIn C).Nonempty) (j : Fin p) : ℝ :=
  (W.combCred j - W.credMin C hC) / gam

theorem mem_labelsIn {C : ι} {j : Fin p} : j ∈ Lb.labelsIn C ↔ Lb.grp j = C := by
  simp [BaseLabels.labelsIn]

theorem childRate_nonneg (hgam : 0 < gam) {C : ι} (hC : (Lb.labelsIn C).Nonempty) {j : Fin p}
    (hj : Lb.grp j = C) : 0 ≤ W.childRate C hC j := by
  unfold childRate credMin
  exact div_nonneg (sub_nonneg.2 (inf'_le _ (mem_labelsIn.2 hj))) hgam.le

theorem childRate_le (hgam : 0 < gam) {C : ι} (hC : (Lb.labelsIn C).Nonempty) (j : Fin p) :
    W.childRate C hC j ≤ (9 * k + 6) * A.eta / gam := by
  obtain ⟨j₀, hj₀, hmin⟩ := exists_mem_eq_inf' hC W.combCred
  unfold childRate credMin
  rw [hmin]
  exact div_le_div_of_nonneg_right (W.combCred_sub_le_R j j₀) hgam.le

/-- The child rates spend at most `kR/γ`. -/
theorem sum_childRate_le (hgam : 0 < gam) {C : ι} (hC : (Lb.labelsIn C).Nonempty)
    (hpk : p ≤ k) :
    ∑ j ∈ Lb.labelsIn C, W.childRate C hC j ≤ k * ((9 * k + 6) * A.eta / gam) := by
  have hR : 0 ≤ (9 * k + 6) * A.eta / gam :=
    div_nonneg (mul_nonneg (by positivity) A.eta_nonneg) hgam.le
  calc ∑ j ∈ Lb.labelsIn C, W.childRate C hC j
      ≤ ∑ _j ∈ Lb.labelsIn C, (9 * k + 6) * A.eta / gam :=
        sum_le_sum fun j _ => W.childRate_le hgam hC j
    _ = #(Lb.labelsIn C) * ((9 * k + 6) * A.eta / gam) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ k * ((9 * k + 6) * A.eta / gam) := by
        apply mul_le_mul_of_nonneg_right _ hR
        have : #(Lb.labelsIn C) ≤ k := (card_le_univ _).trans (by simpa using hpk)
        exact_mod_cast this

/-- Changing units: `|1/γ - 1/z| ≤ η/(γ(γ - η))` for `z = γ ± η`. -/
theorem abs_inv_sub_inv_le {eta z : ℝ} (hgam : 0 < gam) (hηγ : eta < gam)
    (hz : |z - gam| ≤ eta) : |1 / gam - 1 / z| ≤ eta / (gam * (gam - eta)) := by
  have hz' := abs_le.1 hz
  have hzpos : 0 < z := by linarith
  have h1 : 1 / gam - 1 / z = (z - gam) / (gam * z) := by field_simp
  rw [h1, abs_div, abs_of_pos (mul_pos hgam hzpos)]
  calc |z - gam| / (gam * z) ≤ eta / (gam * z) :=
        div_le_div_of_nonneg_right hz (mul_pos hgam hzpos).le
    _ ≤ eta / (gam * (gam - eta)) := by
        apply div_le_div_of_nonneg_left (by linarith [abs_nonneg (z - gam)])
          (mul_pos hgam (by linarith))
        exact mul_le_mul_of_nonneg_left (by linarith) hgam.le

/-- A comparison in child units differs from the supported one by at most `R|1/γ - 1/z|`. -/
theorem child_compare (hgam : 0 < gam) {C : ι} (hC : (Lb.labelsIn C).Nonempty) {z : ℝ}
    (hz : 0 < z) {i j : Fin p} (ho : Lb.isOpen i j) (hg : Lb.grp j = Lb.grp i) :
    (W.finVal i j - W.finVal i (W.σ i)) / z + W.childRate C hC j - W.childRate C hC (W.σ i)
      ≤ -(if V.firstFam (W.σ.symm j) = V.firstFam i then 0 else A.g / 2) / z
        + (9 * k + 6) * A.eta * |1 / gam - 1 / z| := by
  set mg := (if V.firstFam (W.σ.symm j) = V.firstFam i then 0 else A.g / 2)
  have h1 := W.supports_add ho hg
  set Δf := W.finVal i j - W.finVal i (W.σ i)
  set Δc := W.combCred j - W.combCred (W.σ i)
  have h2 : W.childRate C hC j - W.childRate C hC (W.σ i) = Δc / gam := by
    unfold childRate; ring
  have h3 : Δf / z + Δc / gam = (Δf + Δc) / z + Δc * (1 / gam - 1 / z) := by
    field_simp; ring
  have h4 : (Δf + Δc) / z ≤ -mg / z := div_le_div_of_nonneg_right (by linarith) hz.le
  have h5 : Δc * (1 / gam - 1 / z) ≤ (9 * k + 6) * A.eta * |1 / gam - 1 / z| := by
    calc Δc * (1 / gam - 1 / z) ≤ |Δc * (1 / gam - 1 / z)| := le_abs_self _
      _ = |Δc| * |1 / gam - 1 / z| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (W.abs_combCred_sub_le j (W.σ i)) (abs_nonneg _)
  rw [add_sub_assoc, h2, h3]
  linarith

/-- Within one side of `C`, the planned shortfall in child units is at most `R|1/γ - 1/z|`. -/
theorem child_within (hgam : 0 < gam) {C : ι} (hC : (Lb.labelsIn C).Nonempty) {z : ℝ}
    (hz : 0 < z) {i j : Fin p} (ho : Lb.isOpen i j) (hg : Lb.grp j = Lb.grp i)
    (hside : V.firstFam (W.σ.symm j) = V.firstFam i) :
    (W.finVal i j - W.finVal i (W.σ i)) / z + W.childRate C hC j - W.childRate C hC (W.σ i)
      ≤ (9 * k + 6) * A.eta * |1 / gam - 1 / z| := by
  have := W.child_compare hgam hC hz ho hg
  simpa only [hside, ↓reduceIte, neg_zero, zero_div, zero_add] using this

/-- Across the two sides of `C`, the planned advantage in child units is at least
`g/(2z) - R|1/γ - 1/z|`. -/
theorem child_cross (hgam : 0 < gam) {C : ι} (hC : (Lb.labelsIn C).Nonempty) {z : ℝ}
    (hz : 0 < z) {i j : Fin p} (ho : Lb.isOpen i j) (hg : Lb.grp j = Lb.grp i)
    (hside : V.firstFam (W.σ.symm j) ≠ V.firstFam i) :
    (W.finVal i j - W.finVal i (W.σ i)) / z + W.childRate C hC j - W.childRate C hC (W.σ i)
      ≤ -(A.g / (2 * z)) + (9 * k + 6) * A.eta * |1 / gam - 1 / z| := by
  have := W.child_compare hgam hC hz ho hg
  simp only [hside, ↓reduceIte] at this
  have e : -(A.g / 2) / z = -(A.g / (2 * z)) := by field_simp
  linarith

omit [DecidableEq ι] in
/-- In every positive group, the actual pre-grant shortfall in units of a bank worth at least
`γ - η` is at most `R/(γ - η)`. -/
theorem group_short {eta' z : ℝ} (hηγ : eta' < gam) (hz : gam - eta' ≤ z) {i j : Fin p}
    (ho : Lb.isOpen i j) (hg : Lb.grp j = Lb.grp i) :
    (W.finVal i j - W.finVal i (W.σ i)) / z ≤ (9 * k + 6) * A.eta / (gam - eta') := by
  have h1 := W.within_short ho hg
  have hR : 0 ≤ (9 * k + 6) * A.eta := mul_nonneg (by positivity) A.eta_nonneg
  calc (W.finVal i j - W.finVal i (W.σ i)) / z ≤ (9 * k + 6) * A.eta / z :=
        div_le_div_of_nonneg_right h1 (by linarith)
    _ ≤ (9 * k + 6) * A.eta / (gam - eta') :=
        div_le_div_of_nonneg_left hR (by linarith) hz

end Rematch

/-! ## Parameters -/

section Parameters

/-- The shortfall tolerance `τ_k = (1000k)^{-12}`. -/
def tau (k : ℕ) : ℝ := 1 / (1000 * (k : ℝ)) ^ 12

theorem tau_pos {k : ℕ} (hk : 1 ≤ k) : 0 < tau k := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  unfold tau; positivity

theorem tau_le {k : ℕ} (hk : 1 ≤ k) : tau k ≤ 1 / 1000 ^ 12 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold tau
  apply one_div_le_one_div_of_le (by norm_num)
  exact pow_le_pow_left₀ (by norm_num) (by linarith) 12

/-- `τ` is decreasing, so `τ_k ≤ τ_{|G|}` for every group `G` of at most `k` buyers. -/
theorem tau_anti {k k' : ℕ} (hk' : 1 ≤ k') (h : k' ≤ k) : tau k ≤ tau k' := by
  have h1 : (1 : ℝ) ≤ k' := by exact_mod_cast hk'
  have h2 : (k' : ℝ) ≤ k := by exact_mod_cast h
  unfold tau
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith) 12

/-- With `λ = P^{-D}`, `P ≥ 1000(k+2)` and `D ≥ 3`, we have `20k²λ⁵ ≤ τ_k`. This single
smallness condition gives all the inequalities of this section. -/
theorem lam_small_of_P {k D : ℕ} {P lam : ℝ} (hk : 1 ≤ k) (hP : 1000 * ((k : ℝ) + 2) ≤ P)
    (hD : 3 ≤ D) (hlam : lam = 1 / P ^ D) : 20 * (k : ℝ) ^ 2 * lam ^ 5 ≤ tau k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hP1 : 1000 * (k : ℝ) ≤ P := by linarith
  have hPpos : 0 < P := by linarith
  have h1 : P ^ 15 ≤ (P ^ D) ^ 5 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : (1000 * (k : ℝ)) ^ 12 ≤ P ^ 12 := pow_le_pow_left₀ (by positivity) hP1 12
  have h3 : 20 * (k : ℝ) ^ 2 ≤ P ^ 3 := by
    have : (1000 * (k : ℝ)) ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ (by positivity) hP1 3
    nlinarith
  have h4 : 20 * (k : ℝ) ^ 2 * (1000 * (k : ℝ)) ^ 12 ≤ (P ^ D) ^ 5 := by
    calc 20 * (k : ℝ) ^ 2 * (1000 * (k : ℝ)) ^ 12 ≤ P ^ 3 * P ^ 12 :=
          mul_le_mul h3 h2 (by positivity) (by positivity)
      _ = P ^ 15 := by ring
      _ ≤ _ := h1
  rw [hlam, tau, div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

variable {k : ℕ} {lam : ℝ}

/-- The smallness condition forces `λ ≤ 1/10`. -/
theorem lam_le_tenth (hk : 1 ≤ k) (hsmall : 20 * (k : ℝ) ^ 2 * lam ^ 5 ≤ tau k) :
    lam ≤ 1 / 10 := by
  by_contra h
  push Not at h
  have hlam : 0 < lam := by linarith
  have h1 : (1 / 10 : ℝ) ^ 5 < lam ^ 5 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have h2 := tau_le hk
  nlinarith [pow_pos hlam 5]

theorem lam_pow_ten_le (hk : 1 ≤ k) (hlam : 0 < lam)
    (hsmall : 20 * (k : ℝ) ^ 2 * lam ^ 5 ≤ tau k) : lam ^ 10 ≤ lam ^ 5 := by
  have := lam_le_tenth hk hsmall
  exact pow_le_pow_of_le_one hlam.le (by linarith) (by norm_num)

/-- With `η = λ^{10}γ`, the child rates spend `kR/γ < 1/4`, where `R = (9k + 6)η`. -/
theorem spend_lt {gam : ℝ} (hk : 1 ≤ k) (hlam : 0 < lam) (hgam : 0 < gam)
    (hsmall : 20 * (k : ℝ) ^ 2 * lam ^ 5 ≤ tau k) :
    (k : ℝ) * ((9 * k + 6) * (lam ^ 10 * gam) / gam) < 1 / 4 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := lam_pow_ten_le hk hlam hsmall
  have h2 := tau_le hk
  have e : (k : ℝ) * ((9 * k + 6) * (lam ^ 10 * gam) / gam) = k * (9 * k + 6) * lam ^ 10 := by
    field_simp
  rw [e]
  have h3 : (k : ℝ) * (9 * k + 6) ≤ 15 * (k : ℝ) ^ 2 := by nlinarith
  have h4 : (k : ℝ) * (9 * k + 6) * lam ^ 10 ≤ 15 * (k : ℝ) ^ 2 * lam ^ 5 :=
    mul_le_mul h3 h1 (by positivity) (by positivity)
  nlinarith

/-- The physical outside margins `20γ - (9k + 15)η` exceed `18γ`. -/
theorem margin_gt {gam : ℝ} (hk : 1 ≤ k) (hlam : 0 < lam) (hgam : 0 < gam)
    (hsmall : 20 * (k : ℝ) ^ 2 * lam ^ 5 ≤ tau k) :
    18 * gam < 20 * gam - (9 * k + 15) * (lam ^ 10 * gam) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := lam_pow_ten_le hk hlam hsmall
  have h2 := tau_le hk
  have h3 : ((9 : ℝ) * k + 15) ≤ 24 * (k : ℝ) ^ 2 := by nlinarith
  have h4 : ((9 : ℝ) * k + 15) * lam ^ 10 ≤ 24 * (k : ℝ) ^ 2 * lam ^ 5 :=
    mul_le_mul h3 h1 (by positivity) (by positivity)
  have h5 : ((9 : ℝ) * k + 15) * lam ^ 10 < 2 := by nlinarith
  nlinarith

/-- The unit change costs `Rη/(γ(γ - η)) ≤ 20k²λ^{20}`. -/
theorem unit_err_le {gam : ℝ} (hk : 1 ≤ k) (hlam : 0 < lam) (hgam : 0 < gam)
    (hsmall : 20 * (k : ℝ) ^ 2 * lam ^ 5 ≤ tau k) :
    (9 * k + 6) * (lam ^ 10 * gam) * ((lam ^ 10 * gam) / (gam * (gam - lam ^ 10 * gam)))
      ≤ 20 * (k : ℝ) ^ 2 * lam ^ 20 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl := lam_le_tenth hk hsmall
  have h10 : lam ^ 10 ≤ 1 / 4 := by
    calc lam ^ 10 ≤ (1 / 10) ^ 10 := pow_le_pow_left₀ hlam.le hl 10
      _ ≤ 1 / 4 := by norm_num
  have hd : 0 < 1 - lam ^ 10 := by linarith
  have e : (9 * k + 6) * (lam ^ 10 * gam) * ((lam ^ 10 * gam) / (gam * (gam - lam ^ 10 * gam)))
      = (9 * k + 6) * lam ^ 20 / (1 - lam ^ 10) := by
    have : gam - lam ^ 10 * gam = gam * (1 - lam ^ 10) := by ring
    rw [this]; field_simp
  rw [e, div_le_iff₀ hd]
  have h3 : ((9 : ℝ) * k + 6) ≤ 15 * (k : ℝ) ^ 2 := by nlinarith
  have h4 : 0 ≤ lam ^ 20 := by positivity
  have h5 : ((9 : ℝ) * k + 6) ≤ 20 * (k : ℝ) ^ 2 * (1 - lam ^ 10) := by nlinarith
  calc ((9 : ℝ) * k + 6) * lam ^ 20 ≤ 20 * (k : ℝ) ^ 2 * (1 - lam ^ 10) * lam ^ 20 :=
        mul_le_mul_of_nonneg_right h5 h4
    _ = 20 * (k : ℝ) ^ 2 * lam ^ 20 * (1 - lam ^ 10) := by ring

/-- `20k²λ^{20} ≤ τ_{|C|} λ^{15}` for `1 ≤ |C| ≤ k`. -/
theorem unit_err_le_tau {c : ℕ} (hc : 1 ≤ c) (hck : c ≤ k) (hlam : 0 < lam)
    (hsmall : 20 * (k : ℝ) ^ 2 * lam ^ 5 ≤ tau k) :
    20 * (k : ℝ) ^ 2 * lam ^ 20 ≤ tau c * lam ^ 15 := by
  have h1 := tau_anti hc hck
  have e : 20 * (k : ℝ) ^ 2 * lam ^ 20 = (20 * (k : ℝ) ^ 2 * lam ^ 5) * lam ^ 15 := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (hsmall.trans h1) (by positivity)

/-- The advantage `g/(2z) ≥ λ^{13}/3` for `g = λ³η`, `η = λ^{10}γ` and `z ≤ γ + η`. -/
theorem adv_ge {gam z : ℝ} (hk : 1 ≤ k) (hlam : 0 < lam) (hgam : 0 < gam) (hz0 : 0 < z)
    (hz : z ≤ gam + lam ^ 10 * gam) (hsmall : 20 * (k : ℝ) ^ 2 * lam ^ 5 ≤ tau k) :
    lam ^ 13 / 3 ≤ lam ^ 3 * (lam ^ 10 * gam) / (2 * z) := by
  have hl := lam_le_tenth hk hsmall
  have h10 : lam ^ 10 ≤ 1 / 2 := by
    calc lam ^ 10 ≤ (1 / 10) ^ 10 := pow_le_pow_left₀ hlam.le hl 10
      _ ≤ 1 / 2 := by norm_num
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have h13 : 0 < lam ^ 13 := by positivity
  have e : lam ^ 3 * (lam ^ 10 * gam) * 3 = lam ^ 13 * (3 * gam) := by ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ h13.le
  nlinarith

/-- The advantage `λ^{13}/3` leaves at least `4λ^{15}` after the unit error `τ_{|C|}λ^{15}`. -/
theorem adv_leaves {c : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) (hlam : 0 < lam)
    (hsmall : 20 * (k : ℝ) ^ 2 * lam ^ 5 ≤ tau k) :
    4 * lam ^ 15 ≤ lam ^ 13 / 3 - tau c * lam ^ 15 := by
  have hl := lam_le_tenth hk hsmall
  have ht := tau_le hc
  have h2 : lam ^ 2 ≤ 1 / 100 := by
    calc lam ^ 2 ≤ (1 / 10) ^ 2 := pow_le_pow_left₀ hlam.le hl 2
      _ = 1 / 100 := by norm_num
  have h13 : 0 < lam ^ 13 := by positivity
  have e : lam ^ 15 = lam ^ 13 * lam ^ 2 := by ring
  rw [e]
  have : tau c ≤ 1 := ht.trans (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left h2 h13.le, mul_le_mul_of_nonneg_left this
    (mul_nonneg h13.le (sq_nonneg lam))]

/-- In every positive group the pre-grant shortfall `R/(γ - η)` is at most `τ_k`. -/
theorem group_short_le_tau {gam : ℝ} (hk : 1 ≤ k) (hlam : 0 < lam) (hgam : 0 < gam)
    (hsmall : 20 * (k : ℝ) ^ 2 * lam ^ 5 ≤ tau k) :
    (9 * k + 6) * (lam ^ 10 * gam) / (gam - lam ^ 10 * gam) ≤ tau k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl := lam_le_tenth hk hsmall
  have h1 := lam_pow_ten_le hk hlam hsmall
  have h10 : lam ^ 10 ≤ 1 / 4 := by
    calc lam ^ 10 ≤ (1 / 10) ^ 10 := pow_le_pow_left₀ hlam.le hl 10
      _ ≤ 1 / 4 := by norm_num
  have hd : 0 < 1 - lam ^ 10 := by linarith
  have e : (9 * k + 6) * (lam ^ 10 * gam) / (gam - lam ^ 10 * gam)
      = (9 * k + 6) * lam ^ 10 / (1 - lam ^ 10) := by
    have : gam - lam ^ 10 * gam = gam * (1 - lam ^ 10) := by ring
    rw [this]; field_simp
  rw [e, div_le_iff₀ hd]
  have h3 : ((9 : ℝ) * k + 6) ≤ 15 * (k : ℝ) ^ 2 := by nlinarith
  have h4 : ((9 : ℝ) * k + 6) * lam ^ 10 ≤ 15 * (k : ℝ) ^ 2 * lam ^ 5 :=
    mul_le_mul h3 h1 (by positivity) (by positivity)
  have ht := tau_pos hk
  nlinarith

/-- With `g = λ³η`, the choice of parameters gives `pg ≤ η` for `p ≤ k`. -/
theorem pg_le_eta {p : ℕ} {eta : ℝ} (hk : 1 ≤ k) (hpk : p ≤ k) (hlam : 0 < lam) (heta : 0 ≤ eta)
    (hsmall : 20 * (k : ℝ) ^ 2 * lam ^ 5 ≤ tau k) : (p : ℝ) * (lam ^ 3 * eta) ≤ eta := by
  have hl := lam_le_tenth hk hsmall
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpk' : (p : ℝ) ≤ k := by exact_mod_cast hpk
  have ht := tau_le hk
  have h1 : (k : ℝ) ^ 2 * lam ^ 6 ≤ 1 := by
    have : lam ^ 6 = lam ^ 5 * lam := by ring
    rw [this]; nlinarith [pow_pos hlam 5]
  have h2 : (k : ℝ) * lam ^ 3 ≤ 1 := by nlinarith [pow_pos hlam 3]
  have h3 : (p : ℝ) * lam ^ 3 ≤ 1 := by nlinarith [pow_pos hlam 3]
  nlinarith

/-- With `η = λ^{10}γ` and `γ ≤ 1`, we have `2η ≤ λ`. -/
theorem two_eta_le_lam {gam : ℝ} (hk : 1 ≤ k) (hlam : 0 < lam) (hgam : 0 < gam) (hgam1 : gam ≤ 1)
    (hsmall : 20 * (k : ℝ) ^ 2 * lam ^ 5 ≤ tau k) : 2 * (lam ^ 10 * gam) ≤ lam := by
  have hl := lam_le_tenth hk hsmall
  have h9 : lam ^ 9 ≤ 1 / 2 := by
    calc lam ^ 9 ≤ (1 / 10) ^ 9 := pow_le_pow_left₀ hlam.le hl 9
      _ ≤ 1 / 2 := by norm_num
  have e : lam ^ 10 = lam * lam ^ 9 := by ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h9 hlam.le, mul_pos hlam (pow_pos hlam 9)]

/-- **The displayed inequality for designated pairs.** From `|q_i - q_j| ≥ ξ/(2mu)` with
`ξ = λη`, `ε = λ⁵η`, `g = λ³η`, we get `(λ/2)|q_i - q_j| - 4ε > pg` once
`4mu(p + 4)λ < 1`, i.e., `λ` is small compared with `m = O(k²J)` and `u, p ≤ k`. -/
theorem desig_sep_of_params {m u p : ℕ} {eta qi qj : ℝ} (hm : 1 ≤ m) (hu : 1 ≤ u)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (heta : 0 < eta)
    (hgap : lam * eta / (2 * m * u) ≤ |qi - qj|)
    (hsmall : 4 * (m : ℝ) * u * (p + 4) * lam < 1) :
    (p : ℝ) * (lam ^ 3 * eta) < lam / 2 * |qi - qj| - 4 * (lam ^ 5 * eta) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hmu : 0 < (m : ℝ) * u := by positivity
  have h1 : lam / 2 * (lam * eta / (2 * m * u)) ≤ lam / 2 * |qi - qj| :=
    mul_le_mul_of_nonneg_left hgap (by linarith)
  have e : lam / 2 * (lam * eta / (2 * m * u)) = lam ^ 2 * eta / (4 * (m * u)) := by
    field_simp; ring
  rw [e] at h1
  have h5 : lam ^ 5 ≤ lam ^ 3 := pow_le_pow_of_le_one hlam.le hlam1 (by norm_num)
  have h2 : (p : ℝ) * (lam ^ 3 * eta) + 4 * (lam ^ 5 * eta) ≤ ((p : ℝ) + 4) * lam * (lam ^ 2 * eta) := by
    have : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
    nlinarith [mul_le_mul_of_nonneg_right h5 heta.le]
  have h3 : ((p : ℝ) + 4) * lam * (lam ^ 2 * eta) < lam ^ 2 * eta / (4 * (m * u)) := by
    rw [lt_div_iff₀ (by positivity)]
    have hl2 : 0 < lam ^ 2 * eta := by positivity
    nlinarith
  linarith

/-- The options together use the constant rate `2pλ < S/4`, when `S ≥ P^{-b₀}`, `λ = P^{-D}`
with `D ≥ b₀ + 2`, `p ≤ P` and `P ≥ 9`. -/
theorem two_p_lam_lt {p b₀ D : ℕ} {P S : ℝ} (hP : 9 ≤ P) (hp : (p : ℝ) ≤ P) (hD : b₀ + 2 ≤ D)
    (hlam : lam = 1 / P ^ D) (hS : 1 / P ^ b₀ ≤ S) : 2 * p * lam < S / 4 := by
  obtain ⟨e, rfl⟩ : ∃ e, D = b₀ + 2 + e := ⟨D - (b₀ + 2), by omega⟩
  have hPpos : 0 < P := by linarith
  have hb : 0 < P ^ b₀ := by positivity
  have he : 1 ≤ P ^ e := one_le_pow₀ (by linarith)
  have hpow : P ^ (b₀ + 2 + e) = P ^ b₀ * P ^ 2 * P ^ e := by rw [pow_add, pow_add]
  rw [hlam, hpow]
  have h1 : 2 * (p : ℝ) * (1 / (P ^ b₀ * P ^ 2 * P ^ e)) ≤ 2 / (9 * P ^ b₀) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have h2 : 9 * P ≤ P ^ 2 := by nlinarith
    have h3 : (p : ℝ) * (9 * P ^ b₀) ≤ P * (9 * P ^ b₀) := mul_le_mul_of_nonneg_right hp (by positivity)
    have h4 : P * (9 * P ^ b₀) ≤ P ^ b₀ * P ^ 2 * P ^ e := by
      calc P * (9 * P ^ b₀) = P ^ b₀ * (9 * P) * 1 := by ring
        _ ≤ P ^ b₀ * P ^ 2 * P ^ e :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 hb.le) he (by norm_num) (by positivity)
    nlinarith
  have h5 : 2 / (9 * P ^ b₀) < 1 / P ^ b₀ / 4 := by
    rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  linarith

/-- The prescribed plan has `β' = λ^{15} ≥ λ_C^{30}`, where `λ_C = (L(|C| + 2))^{-D}` uses
`|C| > k/2` in place of `k`. -/
theorem beta_prescribed {c D : ℕ} {L : ℝ} (hL : 1 ≤ L) (hc : k < 2 * c) :
    (1 / (L * ((c : ℝ) + 2)) ^ D) ^ 30 ≤ (1 / (L * ((k : ℝ) + 2)) ^ D) ^ 15 := by
  have h1 : (k : ℝ) + 2 ≤ ((c : ℝ) + 2) ^ 2 := by
    have : (k : ℝ) + 1 ≤ 2 * c := by exact_mod_cast hc
    nlinarith
  have h2 : L * ((k : ℝ) + 2) ≤ (L * ((c : ℝ) + 2)) ^ 2 := by
    have : L ≤ L ^ 2 := by nlinarith
    calc L * ((k : ℝ) + 2) ≤ L ^ 2 * ((c : ℝ) + 2) ^ 2 :=
          mul_le_mul this h1 (by positivity) (by positivity)
      _ = _ := by ring
  have h3 : (L * ((k : ℝ) + 2)) ^ (D * 15) ≤ (L * ((c : ℝ) + 2)) ^ (D * 30) := by
    calc (L * ((k : ℝ) + 2)) ^ (D * 15) ≤ ((L * ((c : ℝ) + 2)) ^ 2) ^ (D * 15) :=
          pow_le_pow_left₀ (by positivity) h2 _
      _ = _ := by rw [← pow_mul]; ring_nf
  rw [div_pow, div_pow, one_pow, one_pow, ← pow_mul, ← pow_mul]
  exact one_div_le_one_div_of_le (by positivity) h3

end Parameters

/-! ## The prescribed plan on `C` -/

namespace Rematch

variable {p m u : ℕ} {A : Attempt p m u} {V : Division A} {ι N : Type*} {gam : ℝ}
  {Lb : BaseLabels p ι N A.eta gam} {k : ℕ} (W : Rematch V Lb k) [DecidableEq ι]

/-- **Changing units just once.** With `η = λ^{10}γ`, `g = λ³η` and child bank values
`z_i = γ ± η`, the constant child rates form a prescribed plan on `C`:
* they leave `S' = 1 - Σ rates > 3/4` unspent,
* within each side of `C` the planned shortfall is at most `τ_{|C|} β'` with `β' = λ^{15}`,
* across the two sides the planned advantage is at least `4β'`,
* in every positive group the actual pre-grant shortfall is at most `τ_k`,
* the physical outside margins exceed `18γ`, against rival positive labels and null labels. -/
theorem prescribed_plan (C : ι) (hC : (Lb.labelsIn C).Nonempty) (hk : 1 ≤ k) (hpk : p ≤ k)
    (hgam : 0 < gam) (hlam : 0 < A.lam) (heta : A.eta = A.lam ^ 10 * gam)
    (hg : A.g = A.lam ^ 3 * A.eta) (hsmall : 20 * (k : ℝ) ^ 2 * A.lam ^ 5 ≤ tau k)
    (z : Fin p → ℝ) (hz : ∀ i, |z i - gam| ≤ A.eta) :
    3 / 4 < 1 - ∑ j ∈ Lb.labelsIn C, W.childRate C hC j ∧
    (∀ j, Lb.grp j = C → 0 ≤ W.childRate C hC j) ∧
    (∀ i j, Lb.grp i = C → Lb.isOpen i j → Lb.grp j = C →
      V.firstFam (W.σ.symm j) = V.firstFam i →
      (W.finVal i j - W.finVal i (W.σ i)) / z i + W.childRate C hC j - W.childRate C hC (W.σ i)
        ≤ tau #(Lb.labelsIn C) * A.lam ^ 15) ∧
    (∀ i j, Lb.grp i = C → Lb.isOpen i j → Lb.grp j = C →
      V.firstFam (W.σ.symm j) ≠ V.firstFam i →
      (W.finVal i j - W.finVal i (W.σ i)) / z i + W.childRate C hC j - W.childRate C hC (W.σ i)
        ≤ -(4 * A.lam ^ 15)) ∧
    (∀ i j, Lb.isOpen i j → Lb.grp j = Lb.grp i →
      (W.finVal i j - W.finVal i (W.σ i)) / z i ≤ tau k) ∧
    (∀ i j, Lb.isOpen i j → Lb.grp j ≠ Lb.grp i →
      W.finVal i j < W.finVal i (W.σ i) - 18 * gam) ∧
    (∀ i n, Lb.isOpenNull i n → Lb.baseNull i n < W.finVal i (W.σ i) - 18 * gam) := by
  have hl := lam_le_tenth hk hsmall
  have h10 : A.lam ^ 10 < 1 := by
    calc A.lam ^ 10 ≤ (1 / 10) ^ 10 := pow_le_pow_left₀ hlam.le hl 10
      _ < 1 := by norm_num
  have hηγ : A.eta < gam := by rw [heta]; nlinarith
  have hz0 : ∀ i, 0 < z i := fun i => by linarith [(abs_le.1 (hz i)).1]
  have hR : 0 ≤ (9 * (k : ℝ) + 6) * A.eta := mul_nonneg (by positivity) A.eta_nonneg
  have hcard1 : 1 ≤ #(Lb.labelsIn C) := card_pos.2 hC
  have hcardk : #(Lb.labelsIn C) ≤ k := (card_le_univ _).trans (by simpa using hpk)
  -- the unit error `R|1/γ - 1/z_i| ≤ τ_{|C|} λ^{15}`
  have herr : ∀ i, (9 * (k : ℝ) + 6) * A.eta * |1 / gam - 1 / z i|
      ≤ tau #(Lb.labelsIn C) * A.lam ^ 15 := by
    intro i
    calc (9 * (k : ℝ) + 6) * A.eta * |1 / gam - 1 / z i|
        ≤ (9 * (k : ℝ) + 6) * A.eta * (A.eta / (gam * (gam - A.eta))) :=
          mul_le_mul_of_nonneg_left (abs_inv_sub_inv_le hgam hηγ (hz i)) hR
      _ ≤ 20 * (k : ℝ) ^ 2 * A.lam ^ 20 := by rw [heta]; exact unit_err_le hk hlam hgam hsmall
      _ ≤ _ := unit_err_le_tau hcard1 hcardk hlam hsmall
  refine ⟨?_, fun j hj => W.childRate_nonneg hgam hC hj, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := W.sum_childRate_le hgam hC hpk
    have h2 := spend_lt hk hlam hgam hsmall
    rw [← heta] at h2
    linarith
  · intro i j hi ho hj hside
    exact (W.child_within hgam hC (hz0 i) ho (hj.trans hi.symm) hside).trans (herr i)
  · intro i j hi ho hj hside
    have h1 := W.child_cross hgam hC (hz0 i) ho (hj.trans hi.symm) hside
    have h2 : A.lam ^ 13 / 3 ≤ A.g / (2 * z i) := by
      rw [hg, heta]
      exact adv_ge hk hlam hgam (hz0 i) (by rw [← heta]; linarith [(abs_le.1 (hz i)).2]) hsmall
    have h3 := adv_leaves hk hcard1 hlam hsmall
    linarith [herr i]
  · intro i j ho hg'
    have h1 := W.group_short hηγ (by linarith [(abs_le.1 (hz i)).1]) ho hg' (z := z i)
    have h2 := group_short_le_tau hk hlam hgam hsmall
    rw [← heta] at h2
    linarith
  · intro i j ho hg'
    have h1 := W.outside_margin ho hg'
    have h2 := margin_gt hk hlam hgam hsmall
    rw [← heta] at h2
    linarith
  · intro i n ho
    have h1 := W.outside_marginNull ho
    have h2 := margin_gt hk hlam hgam hsmall
    rw [← heta] at h2
    linarith

end Rematch

end

end LeanAlmostCubic.Section2.SecondDiv
