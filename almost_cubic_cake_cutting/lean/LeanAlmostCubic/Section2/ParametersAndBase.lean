import Mathlib

/-!
# Section 2: the parameters of a division and the base grants

This file formalizes the opening of Section 2 of `good_docs/near_cubic.tex`
("Rounding a division", PDF p. 2, lines 89–128): the concrete parameters
$P=L(k+2)$, $\lambda=P^{-D}$, $\gamma=\beta/P^3$, $\eta=\lambda^{10}\gamma$, $\xi=\lambda\eta$,
$\varepsilon=\lambda^5\eta$, $g=\lambda^3\eta$ and the number of rounds $J$, the regime in which a
division is entered, every numerical inequality between these parameters that Sections 2.1
and 2.2 use (lines 156–167, 198–209, 256–271), and the algebra of the paragraph
"Leaving room for the new banks" (lines 106–128), which turns the input plan into the
base grants.

We fix $L=10^8$, $b_0=5100$ and $D=25000>4b_0+100$.

All big powers are kept behind the definitions `b0` and `D_exp`, which are irreducible, and
`lam` is an `irreducible_def`. Literal exponents such as `x ^ 25000` make the elaborator
unfold `Monoid.npow` and overflow, so every lemma below manipulates the exponents
symbolically and unfolds `b0`, `D_exp` only inside numerical side conditions.
-/

namespace LeanAlmostCubic.Section2

open Finset

/-! ## The parameters -/

/-- The shortfall tolerance $\tau_k=(1000k)^{-12}$ of Section 1. -/
noncomputable def tau (k : ℕ) : ℝ := ((1000 * (k : ℝ)))⁻¹ ^ 12

/-- $b_0=5100$: ordinary divisions have $\beta\ge P^{-b_0}$. -/
@[irreducible] def b0 : ℕ := 5100

/-- The absolute integer $L=10^8\ge1000$. -/
def L_const : ℕ := 100000000

/-- The fixed integer $D=25000>4b_0+100$. -/
@[irreducible] def D_exp : ℕ := 25000

/-- $P=L(k+2)$. -/
def P_scale (k : ℕ) : ℕ := L_const * (k + 2)

/-- $\lambda=P^{-D}$. -/
noncomputable irreducible_def lam (k : ℕ) : ℝ := ((P_scale k : ℝ))⁻¹ ^ D_exp

/-- $\gamma=\beta/P^3$, the constant rate of a group bank. -/
noncomputable def gam (k : ℕ) (beta : ℝ) : ℝ := beta / ((P_scale k : ℝ)) ^ 3

/-- $\eta=\lambda^{10}\gamma$, the accuracy of every color in every positive row. -/
noncomputable def eta (k : ℕ) (beta : ℝ) : ℝ := (lam k) ^ 10 * gam k beta

/-- $\xi=\lambda\eta$, the threshold of the pairing test. -/
noncomputable def xi (k : ℕ) (beta : ℝ) : ℝ := lam k * eta k beta

/-- $\varepsilon=\lambda^5\eta$, the accuracy for buyers paired from the start. -/
noncomputable def eps (k : ℕ) (beta : ℝ) : ℝ := (lam k) ^ 5 * eta k beta

/-- $g=\lambda^3\eta$, the gap of the premium block. -/
noncomputable def gap_g (k : ℕ) (beta : ℝ) : ℝ := (lam k) ^ 3 * eta k beta

/-- The number of rounds $J=5(24D+2)\lceil\log_2P\rceil=O(\log(2k))$. -/
def rounds_J (k : ℕ) : ℕ := 5 * (24 * D_exp + 2) * Nat.clog 2 (P_scale k)

/-- The regime in which a division of a group of `k` buyers is entered: an unspent constant
rate `S` with `beta ≤ S ≤ 1`, and either an ordinary division ($\beta\ge P^{-b_0}$) or a
prescribed one ($\beta\ge\lambda^{30}$ and $S\ge3/4$). -/
def ValidDivRegime (k : ℕ) (S beta : ℝ) : Prop :=
  2 ≤ k ∧ beta ≤ S ∧ S ≤ 1 ∧
    (((P_scale k : ℝ)⁻¹ ^ b0 ≤ beta) ∨ ((lam k) ^ 30 ≤ beta ∧ (3 / 4 : ℝ) ≤ S))

/-- $R=(9k+6)\eta$, the bound on the combined credit range and on the within-group
shortfalls after the second pieces are attached (Section 2.2). -/
noncomputable def R_short (k : ℕ) (beta : ℝ) : ℝ := (9 * (k : ℝ) + 6) * eta k beta

theorem L_const_ge : 1000 ≤ L_const := by unfold L_const; norm_num

theorem D_exp_gt : 4 * b0 + 100 < D_exp := by unfold b0 D_exp; norm_num

/-! ## Basic facts about $P^{-1}$ -/

/-- The reciprocal $P^{-1}$, in terms of which all parameters are powers. -/
noncomputable def pinv (k : ℕ) : ℝ := ((P_scale k : ℝ))⁻¹

theorem lam_eq (k : ℕ) : lam k = pinv k ^ D_exp := by rw [lam_def]; rfl

theorem P_scale_cast (k : ℕ) : (P_scale k : ℝ) = 100000000 * ((k : ℝ) + 2) := by
  simp only [P_scale, L_const, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]

theorem P_pos (k : ℕ) : 0 < (P_scale k : ℝ) := by
  rw [P_scale_cast]; positivity

theorem pinv_pos (k : ℕ) : 0 < pinv k := inv_pos.mpr (P_pos k)

theorem P_mul_pinv (k : ℕ) : (P_scale k : ℝ) * pinv k = 1 := mul_inv_cancel₀ (P_pos k).ne'

theorem pinv_le (k : ℕ) : pinv k ≤ 1 / 200000000 := by
  have h := P_mul_pinv k
  rw [P_scale_cast] at h
  have hp := pinv_pos k
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  nlinarith

theorem pinv_le_one (k : ℕ) : pinv k ≤ 1 := (pinv_le k).trans (by norm_num)

theorem k_mul_pinv_le (k : ℕ) : (k : ℝ) * pinv k ≤ 1 / 100000000 := by
  have h := P_mul_pinv k
  rw [P_scale_cast] at h
  have hp := pinv_pos k
  linarith

/-- $1000k\le P$, so $\tau_k\ge P^{-12}$. -/
theorem thousand_k_le_P (k : ℕ) : 1000 * (k : ℝ) ≤ P_scale k := by
  rw [P_scale_cast]; have hk : (0 : ℝ) ≤ k := k.cast_nonneg; linarith

theorem pinv_pow_le_of_le_D {m n : ℕ} (k : ℕ) (h : m ≤ n) : pinv k ^ n ≤ pinv k ^ m :=
  pow_le_pow_of_le_one (pinv_pos k).le (pinv_le_one k) h

/-! ## Basic facts about $\lambda$ and $\tau$ -/

theorem lam_pos (k : ℕ) : 0 < lam k := by rw [lam_eq]; exact pow_pos (pinv_pos k) _

theorem lam_le_pinv_pow (k : ℕ) {n : ℕ} (hn : n ≤ D_exp) : lam k ≤ pinv k ^ n := by
  rw [lam_eq]; exact pinv_pow_le_of_le_D k hn

theorem lam_pow_eq (k n : ℕ) : lam k ^ n = pinv k ^ (D_exp * n) := by
  rw [lam_eq, ← pow_mul]

theorem lam_lt (k : ℕ) : lam k < 1 / 1000 := by
  have h1 : lam k ≤ pinv k ^ 1 := lam_le_pinv_pow k (by unfold D_exp; norm_num)
  have h2 := pinv_le k
  rw [pow_one] at h1
  linarith

theorem lam_le_one (k : ℕ) : lam k ≤ 1 := (lam_lt k).le.trans (by norm_num)

/-- A power $\lambda^n$ with $n\ge1$ is at most $P^{-m}$ for every $m\le D$. -/
theorem lam_pow_le_pinv_pow (k : ℕ) {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ D_exp) :
    lam k ^ n ≤ pinv k ^ m := by
  have h1 : lam k ^ n ≤ lam k ^ 1 :=
    pow_le_pow_of_le_one (lam_pos k).le (lam_le_one k) hn
  rw [pow_one] at h1
  exact h1.trans (lam_le_pinv_pow k hm)

theorem lam_pow_le_lam (k : ℕ) {n : ℕ} (hn : 1 ≤ n) : lam k ^ n ≤ lam k := by
  have h1 : lam k ^ n ≤ lam k ^ 1 :=
    pow_le_pow_of_le_one (lam_pos k).le (lam_le_one k) hn
  rwa [pow_one] at h1

theorem tau_pos {k : ℕ} (hk : 1 ≤ k) : 0 < tau k := by
  unfold tau
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

theorem tau_ge_pinv_pow {k : ℕ} (hk : 1 ≤ k) : pinv k ^ 12 ≤ tau k := by
  unfold tau pinv
  have h0 : (0 : ℝ) < 1000 * (k : ℝ) := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  exact pow_le_pow_left₀ (inv_pos.mpr (P_pos k)).le (inv_anti₀ h0 (thousand_k_le_P k)) 12

/-- $\tau$ is antitone: a smaller group has a larger tolerance. -/
theorem tau_anti {c k : ℕ} (hc : 1 ≤ c) (hck : c ≤ k) : tau k ≤ tau c := by
  unfold tau
  have h0 : (0 : ℝ) < 1000 * (c : ℝ) := by
    have : (0 : ℝ) < c := by exact_mod_cast hc
    positivity
  have h1 : 1000 * (c : ℝ) ≤ 1000 * (k : ℝ) := by
    have : (c : ℝ) ≤ k := by exact_mod_cast hck
    linarith
  exact pow_le_pow_left₀ (inv_pos.mpr (h0.trans_le h1)).le (inv_anti₀ h0 h1) 12

/-- With $y=(1000k)^{-1}$ we have $ky=1/1000$ and $\tau_k=y^{12}$. -/
theorem k_pow_mul_tau_le {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : n ≤ 12) :
    (k : ℝ) ^ n * tau k ≤ (1 / 1000) ^ n := by
  unfold tau
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set y : ℝ := (1000 * (k : ℝ))⁻¹ with hy
  have hy0 : 0 < y := by positivity
  have hky : (k : ℝ) * y = 1 / 1000 := by
    rw [hy]; field_simp
  have hy1 : y ≤ 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hsplit : (k : ℝ) ^ n * y ^ 12 = ((k : ℝ) * y) ^ n * y ^ (12 - n) := by
    rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hn]
  rw [hsplit, hky]
  have : y ^ (12 - n) ≤ 1 := pow_le_one₀ hy0.le hy1
  have h2 : (0 : ℝ) ≤ (1 / 1000) ^ n := by positivity
  nlinarith

theorem tau_le_one {k : ℕ} (hk : 1 ≤ k) : tau k ≤ 1 := by
  have := k_pow_mul_tau_le hk (n := 0) (by norm_num)
  simp only [pow_zero, one_mul] at this
  exact this

/-! ## The regime -/

section Regime

variable {k : ℕ} {S beta : ℝ}

theorem ValidDivRegime.two_le (h : ValidDivRegime k S beta) : 2 ≤ k := h.1

theorem ValidDivRegime.one_le (h : ValidDivRegime k S beta) : 1 ≤ k := le_trans (by norm_num) h.1

theorem ValidDivRegime.beta_le (h : ValidDivRegime k S beta) : beta ≤ S := h.2.1

theorem ValidDivRegime.S_le_one (h : ValidDivRegime k S beta) : S ≤ 1 := h.2.2.1

theorem ValidDivRegime.k_pos (h : ValidDivRegime k S beta) : (0 : ℝ) < k := by
  have := h.two_le
  have : (2 : ℝ) ≤ k := by exact_mod_cast this
  linarith

theorem ValidDivRegime.beta_pos (h : ValidDivRegime k S beta) : 0 < beta := by
  rcases h.2.2.2 with h1 | ⟨h1, -⟩
  · exact lt_of_lt_of_le (pow_pos (pinv_pos k) _) h1
  · exact lt_of_lt_of_le (pow_pos (lam_pos k) _) h1

theorem ValidDivRegime.S_pos (h : ValidDivRegime k S beta) : 0 < S :=
  h.beta_pos.trans_le h.beta_le

/-- In both regimes $\beta\ge\lambda^{30}$. -/
theorem ValidDivRegime.lam_pow30_le (h : ValidDivRegime k S beta) : lam k ^ 30 ≤ beta := by
  rcases h.2.2.2 with h1 | ⟨h1, -⟩
  · rw [lam_pow_eq]
    exact le_trans (pinv_pow_le_of_le_D k (by unfold b0 D_exp; norm_num)) h1
  · exact h1

theorem gam_eq (k : ℕ) (beta : ℝ) : gam k beta = beta * pinv k ^ 3 := by
  unfold gam pinv; rw [inv_pow, div_eq_mul_inv]

theorem eta_eq (k : ℕ) (beta : ℝ) : eta k beta = lam k ^ 10 * gam k beta := rfl

theorem ValidDivRegime.gam_pos (h : ValidDivRegime k S beta) : 0 < gam k beta := by
  rw [gam_eq]; exact mul_pos h.beta_pos (pow_pos (pinv_pos k) 3)

theorem ValidDivRegime.eta_pos (h : ValidDivRegime k S beta) : 0 < eta k beta :=
  mul_pos (pow_pos (lam_pos k) 10) h.gam_pos

theorem ValidDivRegime.xi_pos (h : ValidDivRegime k S beta) : 0 < xi k beta :=
  mul_pos (lam_pos k) h.eta_pos

theorem ValidDivRegime.eps_pos (h : ValidDivRegime k S beta) : 0 < eps k beta :=
  mul_pos (pow_pos (lam_pos k) 5) h.eta_pos

theorem ValidDivRegime.gap_g_pos (h : ValidDivRegime k S beta) : 0 < gap_g k beta :=
  mul_pos (pow_pos (lam_pos k) 3) h.eta_pos

/-- $\gamma\ge\lambda^{31}$. -/
theorem ValidDivRegime.lam_pow31_le_gam (h : ValidDivRegime k S beta) :
    lam k ^ 31 ≤ gam k beta := by
  rw [gam_eq, pow_succ]
  exact mul_le_mul h.lam_pow30_le (lam_le_pinv_pow k (by unfold D_exp; norm_num))
    (lam_pos k).le h.beta_pos.le

/-- In both regimes $\varepsilon\ge\lambda^{46}$ (line 123). -/
theorem ValidDivRegime.eps_ge_lam46 (h : ValidDivRegime k S beta) :
    (lam k) ^ 46 ≤ eps k beta := by
  unfold eps
  rw [eta_eq]
  have h1 := h.lam_pow31_le_gam
  have h5 : (0 : ℝ) ≤ lam k ^ 5 := pow_nonneg (lam_pos k).le 5
  have h10 : (0 : ℝ) ≤ lam k ^ 10 := pow_nonneg (lam_pos k).le 10
  calc lam k ^ 46 = lam k ^ 5 * (lam k ^ 10 * lam k ^ 31) := by ring
    _ ≤ lam k ^ 5 * (lam k ^ 10 * gam k beta) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h10) h5

end Regime

/-! ## The number of rounds -/

/-- The bisection factor: $(3/4)^{5ac}\le x^{2a}$ whenever $2^{-c}\le x$. -/
theorem three_quarters_pow_le {x : ℝ} {c a : ℕ} (hx : (1 / 2 : ℝ) ^ c ≤ x) :
    (3 / 4 : ℝ) ^ (5 * a * c) ≤ x ^ (2 * a) := by
  calc (3 / 4 : ℝ) ^ (5 * a * c) = ((3 / 4 : ℝ) ^ 5) ^ (a * c) := by
        rw [← pow_mul, mul_assoc]
    _ ≤ ((1 / 2 : ℝ) ^ 2) ^ (a * c) := pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ = ((1 / 2 : ℝ) ^ c) ^ (2 * a) := by
        rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ x ^ (2 * a) := pow_le_pow_left₀ (by positivity) hx _

theorem half_pow_clog_le_pinv (k : ℕ) : (1 / 2 : ℝ) ^ Nat.clog 2 (P_scale k) ≤ pinv k := by
  have hc : (P_scale k : ℝ) ≤ 2 ^ Nat.clog 2 (P_scale k) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) _
  rw [one_div_pow, one_div, pinv]
  exact inv_anti₀ (P_pos k) hc

theorem three_quarters_pow_J_le (k : ℕ) :
    (3 / 4 : ℝ) ^ rounds_J k ≤ pinv k ^ (2 * (24 * D_exp + 2)) :=
  three_quarters_pow_le (half_pow_clog_le_pinv k)

theorem rounds_J_eq (k : ℕ) : rounds_J k = 3000010 * Nat.clog 2 (P_scale k) := by
  unfold rounds_J D_exp; norm_num

theorem rounds_J_le_P (k : ℕ) : (rounds_J k : ℝ) ≤ 3000010 * (P_scale k : ℝ) := by
  have hc : Nat.clog 2 (P_scale k) ≤ P_scale k :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have : rounds_J k ≤ 3000010 * P_scale k := by
    rw [rounds_J_eq]; exact Nat.mul_le_mul_left _ hc
  exact_mod_cast this

/-- $P\le(2k)^{15}$ for $k\ge2$. -/
theorem P_scale_le_two_k_pow {k : ℕ} (hk : 2 ≤ k) : P_scale k ≤ (2 * k) ^ 15 := by
  have h1 : 4 ^ 14 ≤ (2 * k) ^ 14 := Nat.pow_le_pow_left (by omega) 14
  calc P_scale k = 100000000 * (k + 2) := by unfold P_scale L_const; rfl
    _ ≤ 4 ^ 14 * (2 * k) := by norm_num; omega
    _ ≤ (2 * k) ^ 14 * (2 * k) := Nat.mul_le_mul_right _ h1
    _ = (2 * k) ^ 15 := by ring

/-- $J=O(\log(2k))$, with an explicit constant (line 160). -/
theorem rounds_J_le_log :
    ∃ C_J : ℕ, ∀ k ≥ 2, (rounds_J k : ℝ) ≤ (C_J : ℝ) * Real.log (2 * (k : ℝ)) := by
  refine ⟨93000310, fun k hk => ?_⟩
  have hP1 : 1 < P_scale k := by unfold P_scale L_const; omega
  have hpred := Nat.pow_pred_clog_lt_self 2 hP1
  rw [Nat.pred_eq_sub_one] at hpred
  have hlt := lt_of_lt_of_le hpred (P_scale_le_two_k_pow hk)
  rw [rounds_J_eq]
  generalize Nat.clog 2 (P_scale k) = c at hlt ⊢
  have hk2 : (4 : ℝ) ≤ 2 * (k : ℝ) := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hltR : (2 : ℝ) ^ (c - 1) < (2 * (k : ℝ)) ^ 15 := by exact_mod_cast hlt
  have hlog := Real.log_lt_log (by positivity) hltR
  rw [Real.log_pow, Real.log_pow] at hlog
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog4 : Real.log 4 ≤ Real.log (2 * (k : ℝ)) := Real.log_le_log (by norm_num) hk2
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hL1 : 1 < Real.log (2 * (k : ℝ)) := by linarith
  have hc1 : (c : ℝ) ≤ ((c - 1 : ℕ) : ℝ) + 1 := by
    have : c ≤ (c - 1) + 1 := by omega
    exact_mod_cast this
  have hc0 : (0 : ℝ) ≤ ((c - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmul : ((c - 1 : ℕ) : ℝ) * (1 / 2) ≤ ((c - 1 : ℕ) : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2.le hc0
  push_cast at hlog
  clear hlt hltR
  have hcpred : ((c - 1 : ℕ) : ℝ) < 30 * Real.log (2 * (k : ℝ)) := by linarith
  push_cast
  linarith

/-! ## Inequalities of Section 2.1 -/

section Section21

variable {k : ℕ} {S beta : ℝ}

/-- The fractional cells left after $J$ rounds are worth at most $\varepsilon/2$ (line 162):
there are at most $64k^2$ of them, each worth at most $k(3/4)^J$ summed across buyers. -/
theorem ValidDivRegime.bisection_decay_le_half_eps (h : ValidDivRegime k S beta)
    {M_cells : ℕ} (hM : M_cells ≤ 64 * k ^ 2) :
    (M_cells : ℝ) * (k : ℝ) * (3 / 4 : ℝ) ^ (rounds_J k) ≤ eps k beta / 2 := by
  have hJ := three_quarters_pow_J_le k
  have h2 : pinv k ^ (2 * (24 * D_exp + 2)) ≤ lam k ^ 46 * pinv k ^ 3 := by
    rw [lam_pow_eq, ← pow_add]
    exact pinv_pow_le_of_le_D k (by unfold D_exp; norm_num)
  have hM' : (M_cells : ℝ) ≤ 64 * (k : ℝ) ^ 2 := by exact_mod_cast hM
  have hkx := k_mul_pinv_le k
  have he := h.eps_ge_lam46
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hy0 := pinv_pos k
  have hq0 : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ rounds_J k := by positivity
  have hL0 : (0 : ℝ) ≤ lam k ^ 46 := pow_nonneg (lam_pos k).le 46
  generalize (3 / 4 : ℝ) ^ rounds_J k = q at hJ hq0 ⊢
  generalize pinv k ^ (2 * (24 * D_exp + 2)) = Q at hJ h2
  generalize lam k ^ 46 = L at h2 he hL0
  generalize pinv k = y at hkx hy0 h2
  have h3 : (M_cells : ℝ) * k * q ≤ 64 * (k : ℝ) ^ 2 * k * (L * y ^ 3) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hM' hk0) (hJ.trans h2) hq0 (by positivity)
  have h4 : 64 * (k : ℝ) ^ 2 * k * (L * y ^ 3) = 64 * ((k : ℝ) * y) ^ 3 * L := by ring
  have h5 : ((k : ℝ) * y) ^ 3 ≤ (1 / 100000000) ^ 3 := pow_le_pow_left₀ (by positivity) hkx 3
  have h6 : 64 * ((k : ℝ) * y) ^ 3 * L ≤ 64 * (1 / 100000000) ^ 3 * L :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (by norm_num)) hL0
  linarith

/-- At most $J\xi\le\eta/2$ of accuracy is lost to the reductions (line 163). -/
theorem ValidDivRegime.rounds_J_mul_xi_le (h : ValidDivRegime k S beta) :
    (rounds_J k : ℝ) * xi k beta ≤ eta k beta / 2 := by
  have hJ := rounds_J_le_P k
  have hl : lam k ≤ pinv k ^ 2 := lam_le_pinv_pow k (by unfold D_exp; norm_num)
  have hP := P_mul_pinv k
  have hy := pinv_le k
  have hy0 := pinv_pos k
  have he := h.eta_pos
  have hl0 := (lam_pos k).le
  have h1 : (rounds_J k : ℝ) * lam k ≤ 3000010 * (P_scale k : ℝ) * pinv k ^ 2 :=
    mul_le_mul hJ hl hl0 (by positivity)
  have h2 : 3000010 * (P_scale k : ℝ) * pinv k ^ 2 = 3000010 * pinv k := by
    linear_combination (3000010 * pinv k) * hP
  have h3 : (rounds_J k : ℝ) * lam k ≤ 1 / 2 := by linarith
  unfold xi
  calc (rounds_J k : ℝ) * (lam k * eta k beta) = ((rounds_J k : ℝ) * lam k) * eta k beta := by
        ring
    _ ≤ (1 / 2) * eta k beta := mul_le_mul_of_nonneg_right h3 he.le
    _ = eta k beta / 2 := by ring

end Section21

/-! ## Inequalities of Section 2.2 -/

section Section22

variable {k : ℕ} {S beta : ℝ}

/-- The options use the constant rate $2p\lambda<S/4$ (line 197). -/
theorem ValidDivRegime.options_rate_lt (h : ValidDivRegime k S beta) {p : ℕ} (hp : p ≤ k) :
    2 * (p : ℝ) * lam k < S / 4 := by
  have hpk : (p : ℝ) ≤ k := by exact_mod_cast hp
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hkx := k_mul_pinv_le k
  have hy := pinv_le k
  have hy0 := pinv_pos k
  have hl0 := (lam_pos k).le
  have hbS := h.beta_le
  rcases h.2.2.2 with h1 | ⟨-, hS⟩
  · have hl : lam k ≤ pinv k ^ b0 * pinv k ^ 2 := by
      rw [← pow_add]; exact lam_le_pinv_pow k (by unfold b0 D_exp; norm_num)
    have hB0 : 0 < pinv k ^ b0 := pow_pos hy0 _
    change pinv k ^ b0 ≤ beta at h1
    generalize pinv k ^ b0 = B at hl hB0 h1
    generalize pinv k = y at hkx hy hy0 hl
    have h2 : 2 * (p : ℝ) * lam k ≤ 2 * k * (B * y ^ 2) :=
      mul_le_mul (by linarith) hl hl0 (by positivity)
    have h3 : (k : ℝ) * y * y ≤ 1 / 100000000 * (1 / 200000000) :=
      mul_le_mul hkx hy hy0.le (by norm_num)
    have h4 : 2 * (k : ℝ) * (B * y ^ 2) = 2 * ((k * y * y) * B) := by ring
    have h5 : (k : ℝ) * y * y * B ≤ 1 / 100000000 * (1 / 200000000) * B :=
      mul_le_mul_of_nonneg_right h3 hB0.le
    linarith
  · have hl : lam k ≤ pinv k ^ 1 := lam_le_pinv_pow k (by unfold D_exp; norm_num)
    rw [pow_one] at hl
    have h2 : 2 * (p : ℝ) * lam k ≤ 2 * k * pinv k :=
      mul_le_mul (by linarith) hl hl0 (by positivity)
    linarith

/-- The separation of a designated pair, $\frac{\lambda}{2}\cdot\frac{\xi}{2mu}$, is
$\frac{\lambda^2\eta}{4mu}$ (line 199). -/
theorem half_lam_mul_sep_eq (k : ℕ) (beta : ℝ) (m u : ℕ) :
    lam k / 2 * (xi k beta / (2 * (m : ℝ) * (u : ℝ))) =
      (lam k) ^ 2 * eta k beta / (4 * (m : ℝ) * (u : ℝ)) := by
  unfold xi; ring

/-- For every designated pair, $\frac{\lambda^2\eta}{4mu}-4\varepsilon>pg$ (line 199), since
$m=O(k^2J)$, $u,p\le k$ and $\lambda$ is small. -/
theorem ValidDivRegime.designated_sep_gt_pg (h : ValidDivRegime k S beta) {m u p : ℕ}
    (hm1 : 1 ≤ m) (hm : m ≤ 64 * k ^ 2 * rounds_J k) (hu1 : 1 ≤ u) (hu : u ≤ k) (hp : p ≤ k) :
    (lam k) ^ 2 * eta k beta / (4 * (m : ℝ) * (u : ℝ)) - 4 * eps k beta >
      (p : ℝ) * gap_g k beta := by
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hu0 : (1 : ℝ) ≤ u := by exact_mod_cast hu1
  have hmR : (m : ℝ) ≤ 64 * (k : ℝ) ^ 2 * rounds_J k := by exact_mod_cast hm
  have huR : (u : ℝ) ≤ k := by exact_mod_cast hu
  have hpR : (p : ℝ) ≤ k := by exact_mod_cast hp
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hJ := rounds_J_le_P k
  have hl7 : lam k ≤ pinv k ^ 7 := lam_le_pinv_pow k (by unfold D_exp; norm_num)
  have hl3 : lam k ^ 3 ≤ lam k := lam_pow_le_lam k (by norm_num)
  have hl0 := lam_pos k
  have he := h.eta_pos
  have hP := P_mul_pinv k
  have hkx := k_mul_pinv_le k
  have hy := pinv_le k
  have hy0 := pinv_pos k
  have hP0 := P_pos k
  have key : 4 * (m : ℝ) * u * (p * lam k + 4 * lam k ^ 3) < 1 := by
    have h1 : (p : ℝ) * lam k + 4 * lam k ^ 3 ≤ ((k : ℝ) + 4) * pinv k ^ 7 := by
      have : (p : ℝ) * lam k + 4 * lam k ^ 3 ≤ ((k : ℝ) + 4) * lam k := by nlinarith
      exact this.trans (mul_le_mul_of_nonneg_left hl7 (by positivity))
    have h2 : 4 * (m : ℝ) * u ≤ 4 * (64 * (k : ℝ) ^ 2 * (3000010 * P_scale k)) * k := by
      have hm' : (m : ℝ) ≤ 64 * (k : ℝ) ^ 2 * (3000010 * P_scale k) :=
        hmR.trans (mul_le_mul_of_nonneg_left hJ (by positivity))
      have := mul_le_mul hm' huR (by positivity) (by positivity)
      linarith
    have h3 : 4 * (64 * (k : ℝ) ^ 2 * (3000010 * P_scale k)) * k * (((k : ℝ) + 4) * pinv k ^ 7)
        = 768002560 * ((k : ℝ) * pinv k) ^ 3 * ((((k : ℝ) + 4) * pinv k) * pinv k ^ 2) *
          ((P_scale k : ℝ) * pinv k) := by ring
    have h4 : (((k : ℝ) + 4) * pinv k) * pinv k ^ 2 ≤ 1 := by
      have ha : ((k : ℝ) + 4) * pinv k ≤ 1 := by nlinarith
      have hb : pinv k ^ 2 ≤ 1 := pow_le_one₀ hy0.le (by linarith)
      calc (((k : ℝ) + 4) * pinv k) * pinv k ^ 2 ≤ 1 * 1 :=
            mul_le_mul ha hb (by positivity) (by norm_num)
        _ = 1 := by norm_num
    have h5 : ((k : ℝ) * pinv k) ^ 3 ≤ (1 / 100000000) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hkx 3
    have h6 : ((k : ℝ) * pinv k) ^ 3 * ((((k : ℝ) + 4) * pinv k) * pinv k ^ 2) ≤
        (1 / 100000000) ^ 3 := by
      calc ((k : ℝ) * pinv k) ^ 3 * ((((k : ℝ) + 4) * pinv k) * pinv k ^ 2)
          ≤ ((k : ℝ) * pinv k) ^ 3 * 1 :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ ≤ (1 / 100000000) ^ 3 := by linarith
    have h7 := mul_le_mul h2 h1 (by positivity) (by positivity)
    rw [h3, hP, mul_one] at h7
    linarith
  have hA : 0 < 4 * (m : ℝ) * u := by positivity
  have hle : 0 < lam k ^ 2 * eta k beta := mul_pos (pow_pos hl0 2) he
  unfold eps gap_g
  rw [gt_iff_lt, lt_sub_iff_add_lt, lt_div_iff₀ hA]
  calc ((p : ℝ) * (lam k ^ 3 * eta k beta) + 4 * (lam k ^ 5 * eta k beta)) * (4 * m * u)
      = (lam k ^ 2 * eta k beta) * (4 * m * u * (p * lam k + 4 * lam k ^ 3)) := by ring
    _ < (lam k ^ 2 * eta k beta) * 1 := mul_lt_mul_of_pos_left key hle
    _ = lam k ^ 2 * eta k beta := mul_one _

/-! ### A successful first attempt (lines 165–167) -/

theorem ValidDivRegime.lam_pow10_le_half (_h : ValidDivRegime k S beta) :
    lam k ^ 10 ≤ 1 / 2 := by
  have := lam_pow_le_lam k (n := 10) (by norm_num)
  have := lam_lt k
  linarith

theorem ValidDivRegime.eta_lt_gam (h : ValidDivRegime k S beta) : eta k beta < gam k beta := by
  rw [eta_eq]
  have ha : lam k ^ 10 < 1 := by have := h.lam_pow10_le_half; linarith
  have := mul_lt_mul_of_pos_right ha h.gam_pos
  linarith

/-- $0<\gamma-\eta$. -/
theorem ValidDivRegime.gam_sub_eta_pos (h : ValidDivRegime k S beta) :
    0 < gam k beta - eta k beta := by
  have := h.eta_lt_gam; linarith

/-- Shortfalls $2\eta\le\tau_k(\gamma-\eta)$ inside each positive group (line 166). -/
theorem ValidDivRegime.two_eta_le_tau_mul (h : ValidDivRegime k S beta) :
    2 * eta k beta ≤ tau k * (gam k beta - eta k beta) := by
  have hl : lam k ^ 10 ≤ pinv k ^ 13 :=
    lam_pow_le_pinv_pow k (by norm_num) (by unfold D_exp; norm_num)
  have ht := tau_ge_pinv_pow h.one_le
  have ht1 := tau_le_one h.one_le
  have hy := pinv_le k
  have hy0 := pinv_pos k
  have hg := h.gam_pos
  have hl0 : 0 ≤ lam k ^ 10 := pow_nonneg (lam_pos k).le 10
  have key : lam k ^ 10 * (2 + tau k) ≤ tau k := by
    have h1 : lam k ^ 10 * (2 + tau k) ≤ 3 * pinv k ^ 13 := by
      calc lam k ^ 10 * (2 + tau k) ≤ lam k ^ 10 * 3 :=
            mul_le_mul_of_nonneg_left (by linarith) hl0
        _ ≤ 3 * pinv k ^ 13 := by linarith
    have h2 : 3 * pinv k * pinv k ^ 12 ≤ 1 * pinv k ^ 12 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_pos hy0 12).le
    have h3 : pinv k ^ 13 = pinv k * pinv k ^ 12 := by ring
    rw [h3] at h1
    linarith
  rw [eta_eq]
  have := mul_le_mul_of_nonneg_right key hg.le
  nlinarith

/-- Outside margins above $20\gamma-2\eta$ still exceed $\gamma+\eta$ (line 165). -/
theorem ValidDivRegime.gam_add_eta_lt (h : ValidDivRegime k S beta) :
    gam k beta + eta k beta < 20 * gam k beta - 2 * eta k beta := by
  have := h.eta_lt_gam
  have := h.gam_pos
  linarith

/-! ### The second division and the change of units (lines 249–271) -/

/-- The condition $\lvert C\rvert>k/2$, in the form used below. -/
theorem lt_two_mul_of_half_lt {k cCard : ℕ} (h : (k : ℝ) / 2 < cCard) : k < 2 * cCard := by
  have : (k : ℝ) < 2 * cCard := by linarith
  exact_mod_cast this

theorem two_le_card {k cCard : ℕ} (hk : 2 ≤ k) (hc : k < 2 * cCard) : 2 ≤ cCard := by omega

/-- The rates of the prescribed plan spend at most $kR/\gamma<1/4$ (line 259). -/
theorem ValidDivRegime.k_mul_R_div_gam_lt (h : ValidDivRegime k S beta) :
    (k : ℝ) * R_short k beta / gam k beta < 1 / 4 := by
  have hg := h.gam_pos
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast h.two_le
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have ha : lam k ^ 10 ≤ pinv k ^ 2 :=
    lam_pow_le_pinv_pow k (by norm_num) (by unfold D_exp; norm_num)
  have ha0 : 0 ≤ lam k ^ 10 := pow_nonneg (lam_pos k).le 10
  have hkx := k_mul_pinv_le k
  have hy0 := pinv_pos k
  have h1 : (9 * (k : ℝ) + 6) ≤ 12 * k := by linarith
  have h2 : (k : ℝ) * (9 * k + 6) * lam k ^ 10 ≤ (k : ℝ) * (12 * k) * pinv k ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left h1 hk0) ha ha0 (by positivity)
  have h3 : (k : ℝ) * (12 * k) * pinv k ^ 2 = 12 * ((k : ℝ) * pinv k) ^ 2 := by ring
  have h4 : ((k : ℝ) * pinv k) ^ 2 ≤ (1 / 100000000) ^ 2 := pow_le_pow_left₀ (by positivity) hkx 2
  have key : (k : ℝ) * (9 * k + 6) * lam k ^ 10 < 1 / 4 := by linarith
  rw [div_lt_iff₀ hg]
  unfold R_short
  rw [eta_eq]
  calc (k : ℝ) * ((9 * k + 6) * (lam k ^ 10 * gam k beta))
      = ((k : ℝ) * (9 * k + 6) * lam k ^ 10) * gam k beta := by ring
    _ < 1 / 4 * gam k beta := mul_lt_mul_of_pos_right key hg

theorem ValidDivRegime.R_short_nonneg (h : ValidDivRegime k S beta) : 0 ≤ R_short k beta := by
  unfold R_short
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  exact mul_nonneg (by linarith) h.eta_pos.le

/-- A comparison in child units differs from the supported one by at most
$R\lvert1/\gamma-1/z_i\rvert\le R\eta/(\gamma(\gamma-\eta))$ (line 263). -/
theorem ValidDivRegime.R_mul_abs_inv_sub_le (h : ValidDivRegime k S beta) {z : ℝ}
    (hz1 : gam k beta - eta k beta ≤ z) (hz2 : z ≤ gam k beta + eta k beta) :
    R_short k beta * |1 / gam k beta - 1 / z| ≤
      R_short k beta * eta k beta / (gam k beta * (gam k beta - eta k beta)) := by
  have hg := h.gam_pos
  have hd := h.gam_sub_eta_pos
  have he := h.eta_pos
  have hz0 : 0 < z := lt_of_lt_of_le hd hz1
  have hR := h.R_short_nonneg
  have habs : |z - gam k beta| ≤ eta k beta := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hgz : 0 < gam k beta * z := mul_pos hg hz0
  have h1 : |1 / gam k beta - 1 / z| = |z - gam k beta| / (gam k beta * z) := by
    rw [div_sub_div _ _ hg.ne' hz0.ne', abs_div, abs_of_pos hgz]
    congr 2; ring
  have h2 : |z - gam k beta| / (gam k beta * z) ≤
      eta k beta / (gam k beta * (gam k beta - eta k beta)) :=
    div_le_div₀ he.le habs (mul_pos hg hd) (mul_le_mul_of_nonneg_left hz1 hg.le)
  rw [h1, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h2 hR

/-- $R\eta/(\gamma(\gamma-\eta))\le20k^2\lambda^{20}$ (line 264). -/
theorem ValidDivRegime.R_eta_div_le (h : ValidDivRegime k S beta) :
    R_short k beta * eta k beta / (gam k beta * (gam k beta - eta k beta)) ≤
      20 * (k : ℝ) ^ 2 * (lam k) ^ 20 := by
  have hg := h.gam_pos
  have hd := h.gam_sub_eta_pos
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast h.two_le
  have ha := h.lam_pow10_le_half
  have ha0 : 0 ≤ lam k ^ 10 := pow_nonneg (lam_pos k).le 10
  rw [div_le_iff₀ (mul_pos hg hd)]
  unfold R_short
  rw [eta_eq, show lam k ^ 20 = (lam k ^ 10) ^ 2 by ring]
  generalize lam k ^ 10 = a at ha ha0 ⊢
  generalize gam k beta = g at hg hd ⊢
  have key : 9 * (k : ℝ) + 6 ≤ 20 * (k : ℝ) ^ 2 * (1 - a) := by
    nlinarith [mul_nonneg (sq_nonneg (k : ℝ)) (show (0 : ℝ) ≤ 1 / 2 - a by linarith),
      mul_nonneg (show (0 : ℝ) ≤ k - 2 by linarith) (show (0 : ℝ) ≤ k by linarith)]
  calc (9 * (k : ℝ) + 6) * (a * g) * (a * g) = (9 * (k : ℝ) + 6) * (a ^ 2 * g ^ 2) := by ring
    _ ≤ 20 * (k : ℝ) ^ 2 * (1 - a) * (a ^ 2 * g ^ 2) :=
        mul_le_mul_of_nonneg_right key (by positivity)
    _ = 20 * (k : ℝ) ^ 2 * a ^ 2 * (g * (g - a * g)) := by ring

/-- $20k^2\lambda^{20}\le\tau_{\lvert C\rvert}\lambda^{15}$ when $\lvert C\rvert\le k$
(line 264). -/
theorem ValidDivRegime.twenty_k_sq_lam20_le (h : ValidDivRegime k S beta) {cCard : ℕ}
    (hc : k < 2 * cCard) (hck : cCard ≤ k) :
    20 * (k : ℝ) ^ 2 * (lam k) ^ 20 ≤ tau cCard * (lam k) ^ 15 := by
  have hc1 : 1 ≤ cCard := by have := h.two_le; omega
  have ht := (tau_ge_pinv_pow h.one_le).trans (tau_anti hc1 hck)
  have hl : lam k ^ 5 ≤ pinv k ^ 14 :=
    lam_pow_le_pinv_pow k (by norm_num) (by unfold D_exp; norm_num)
  have hkx := k_mul_pinv_le k
  have hy0 := pinv_pos k
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h1 : 20 * (k : ℝ) ^ 2 * lam k ^ 5 ≤ 20 * (k : ℝ) ^ 2 * pinv k ^ 14 :=
    mul_le_mul_of_nonneg_left hl (by positivity)
  have h2 : 20 * (k : ℝ) ^ 2 * pinv k ^ 14 = 20 * ((k : ℝ) * pinv k) ^ 2 * pinv k ^ 12 := by ring
  have h3 : ((k : ℝ) * pinv k) ^ 2 ≤ (1 / 100000000) ^ 2 := pow_le_pow_left₀ (by positivity) hkx 2
  have h4 : 20 * ((k : ℝ) * pinv k) ^ 2 * pinv k ^ 12 ≤ 1 * pinv k ^ 12 :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_pos hy0 12).le
  have key : 20 * (k : ℝ) ^ 2 * lam k ^ 5 ≤ tau cCard := by linarith
  calc 20 * (k : ℝ) ^ 2 * lam k ^ 20 = (20 * (k : ℝ) ^ 2 * lam k ^ 5) * lam k ^ 15 := by ring
    _ ≤ tau cCard * lam k ^ 15 := mul_le_mul_of_nonneg_right key (pow_nonneg (lam_pos k).le 15)

/-- The advantage $g/(2z_i)\ge\lambda^{13}/3$ leaves at least $4\lambda^{15}$ after the
change of units (line 266). -/
theorem ValidDivRegime.four_lam15_le (h : ValidDivRegime k S beta) {cCard : ℕ}
    (hc : k < 2 * cCard) {z : ℝ}
    (hz1 : gam k beta - eta k beta ≤ z) (hz2 : z ≤ gam k beta + eta k beta) :
    4 * (lam k) ^ 15 ≤ gap_g k beta / (2 * z) - tau cCard * (lam k) ^ 15 := by
  have hc1 : 1 ≤ cCard := by have := h.two_le; omega
  have ht1 := tau_le_one hc1
  have ht0 := (tau_pos hc1).le
  have hg := h.gam_pos
  have hd := h.gam_sub_eta_pos
  have hz0 : 0 < z := lt_of_lt_of_le hd hz1
  have ha := h.lam_pow10_le_half
  have hl0 := lam_pos k
  have hgg : gap_g k beta = lam k ^ 13 * gam k beta := by
    unfold gap_g; rw [eta_eq]; ring
  have hg0 : 0 ≤ gap_g k beta := by rw [hgg]; positivity
  have h2z : 2 * z ≤ 3 * gam k beta := by
    have : eta k beta ≤ 1 / 2 * gam k beta := by
      rw [eta_eq]; exact mul_le_mul_of_nonneg_right ha hg.le
    linarith
  have h1 : gap_g k beta / (3 * gam k beta) ≤ gap_g k beta / (2 * z) :=
    div_le_div_of_nonneg_left hg0 (by positivity) h2z
  have h3 : gap_g k beta / (3 * gam k beta) = lam k ^ 13 / 3 := by
    rw [hgg]; field_simp
  have hq : lam k ^ 2 ≤ 1 / 15 := by
    have := lam_lt k
    nlinarith
  have h4 : (4 + tau cCard) * lam k ^ 2 ≤ 1 / 3 := by nlinarith
  have h5 : (4 + tau cCard) * lam k ^ 15 ≤ lam k ^ 13 / 3 := by
    have := mul_le_mul_of_nonneg_right h4 (pow_nonneg hl0.le 13)
    calc (4 + tau cCard) * lam k ^ 15 = (4 + tau cCard) * lam k ^ 2 * lam k ^ 13 := by ring
      _ ≤ 1 / 3 * lam k ^ 13 := this
      _ = lam k ^ 13 / 3 := by ring
  linarith

/-- $P_k\le P_{\lvert C\rvert}^2$ when $\lvert C\rvert>k/2$. -/
theorem P_scale_le_sq {k cCard : ℕ} (hc : k < 2 * cCard) :
    P_scale k ≤ P_scale cCard ^ 2 := by
  unfold P_scale L_const
  have h1 : k + 2 ≤ 100000000 * (cCard + 2) := by omega
  have h2 : 100000000 ≤ 100000000 * (cCard + 2) := Nat.le_mul_of_pos_right _ (by omega)
  calc 100000000 * (k + 2) ≤ 100000000 * (100000000 * (cCard + 2)) :=
        Nat.mul_le_mul_left _ h1
    _ ≤ 100000000 * (cCard + 2) * (100000000 * (cCard + 2)) := Nat.mul_le_mul_right _ h2
    _ = (100000000 * (cCard + 2)) ^ 2 := by ring

/-- $\lambda_C^{30}\le\lambda^{15}$, where $\lambda_C$ uses $\lvert C\rvert>k/2$ in place of
$k$ (line 267). -/
theorem lam_card_pow30_le {k cCard : ℕ} (hc : k < 2 * cCard) :
    (lam cCard) ^ 30 ≤ (lam k) ^ 15 := by
  have hP : (P_scale k : ℝ) ≤ (P_scale cCard : ℝ) ^ 2 := by exact_mod_cast P_scale_le_sq hc
  have hy : pinv cCard ^ 2 ≤ pinv k := by
    unfold pinv
    rw [inv_pow]
    exact inv_anti₀ (P_pos k) hP
  rw [lam_pow_eq, lam_pow_eq, show D_exp * 30 = 2 * (D_exp * 15) by ring, pow_mul]
  exact pow_le_pow_left₀ (by positivity) hy _

/-- The prescribed plan of the second division has parameter $\beta'=\lambda^{15}$ and lies in
the regime of a group of $\lvert C\rvert$ buyers (lines 266–268). -/
theorem ValidDivRegime.prescribed_regime (h : ValidDivRegime k S beta) {cCard : ℕ}
    (hc : k < 2 * cCard) {S' : ℝ} (hS1 : 3 / 4 ≤ S') (hS2 : S' ≤ 1) :
    ValidDivRegime cCard S' ((lam k) ^ 15) := by
  refine ⟨two_le_card h.two_le hc, ?_, hS2, Or.inr ⟨lam_card_pow30_le hc, hS1⟩⟩
  have := lam_pow_le_lam k (n := 15) (by norm_num)
  have := lam_lt k
  linarith

/-- Physical outside margins are at least $20\gamma-(9k+15)\eta>18\gamma>\gamma+\eta$
(line 254). -/
theorem ValidDivRegime.eighteen_gam_bounds (h : ValidDivRegime k S beta) :
    gam k beta + eta k beta < 18 * gam k beta ∧
      18 * gam k beta < 20 * gam k beta - (9 * (k : ℝ) + 15) * eta k beta := by
  have hg := h.gam_pos
  have hlt := h.eta_lt_gam
  refine ⟨by linarith, ?_⟩
  have ha : lam k ^ 10 ≤ pinv k ^ 2 :=
    lam_pow_le_pinv_pow k (by norm_num) (by unfold D_exp; norm_num)
  have ha0 : 0 ≤ lam k ^ 10 := pow_nonneg (lam_pos k).le 10
  have hkx := k_mul_pinv_le k
  have hy := pinv_le k
  have hy0 := pinv_pos k
  have h1 : (9 * (k : ℝ) + 15) * lam k ^ 10 ≤ (9 * (k : ℝ) + 15) * pinv k ^ 2 :=
    mul_le_mul_of_nonneg_left ha (by positivity)
  have h2 : (9 * (k : ℝ) + 15) * pinv k ^ 2 = 9 * ((k : ℝ) * pinv k) * pinv k +
      15 * pinv k * pinv k := by ring
  have h3 : (k : ℝ) * pinv k * pinv k ≤ 1 / 100000000 * 1 :=
    mul_le_mul hkx (by linarith) hy0.le (by norm_num)
  have h4 : pinv k * pinv k ≤ 1 * 1 := mul_le_mul (by linarith) (by linarith) hy0.le (by norm_num)
  have key : (9 * (k : ℝ) + 15) * lam k ^ 10 < 2 := by nlinarith
  rw [eta_eq]
  have := mul_lt_mul_of_pos_right key hg
  nlinarith

/-- In every positive group the actual pre-grant shortfall is at most
$R/(\gamma-\eta)\le\tau_k$ (line 268). -/
theorem ValidDivRegime.R_div_le_tau (h : ValidDivRegime k S beta) :
    R_short k beta / (gam k beta - eta k beta) ≤ tau k := by
  have hg := h.gam_pos
  have hd := h.gam_sub_eta_pos
  have ht := tau_ge_pinv_pow h.one_le
  have ht1 := tau_le_one h.one_le
  have ha : lam k ^ 10 ≤ pinv k ^ 13 :=
    lam_pow_le_pinv_pow k (by norm_num) (by unfold D_exp; norm_num)
  have ha0 : 0 ≤ lam k ^ 10 := pow_nonneg (lam_pos k).le 10
  have hkx := k_mul_pinv_le k
  have hy := pinv_le k
  have hy0 := pinv_pos k
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have key : (9 * (k : ℝ) + 6 + tau k) * lam k ^ 10 ≤ tau k := by
    have h1 : (9 * (k : ℝ) + 6 + tau k) * lam k ^ 10 ≤ (9 * (k : ℝ) + 7) * pinv k ^ 13 :=
      mul_le_mul (by linarith) ha ha0 (by positivity)
    have h2 : (9 * (k : ℝ) + 7) * pinv k ^ 13 =
        (9 * ((k : ℝ) * pinv k) + 7 * pinv k) * pinv k ^ 12 := by ring
    have h3 : (9 * ((k : ℝ) * pinv k) + 7 * pinv k) * pinv k ^ 12 ≤ 1 * pinv k ^ 12 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_pos hy0 12).le
    linarith
  rw [div_le_iff₀ hd]
  unfold R_short
  rw [eta_eq]
  have := mul_le_mul_of_nonneg_right key hg.le
  nlinarith

end Section22

/-! ## Inequalities for the base grants (lines 106–117) -/

section BaseInequalities

variable {k : ℕ} {S beta : ℝ}

/-- The credits and the additions $\beta/(8k)$ cost less than $\beta/4$ in total. -/
theorem ValidDivRegime.additions_lt (h : ValidDivRegime k S beta) :
    (k : ℝ) * ((k : ℝ) ^ 2 * tau k * beta + beta / (8 * k)) < beta / 4 := by
  have hb := h.beta_pos
  have hk := h.k_pos
  have t3 := k_pow_mul_tau_le h.one_le (n := 3) (by norm_num)
  have h1 : (k : ℝ) * ((k : ℝ) ^ 2 * tau k * beta + beta / (8 * k)) =
      ((k : ℝ) ^ 3 * tau k) * beta + beta / 8 := by
    field_simp
  have h2 := mul_le_mul_of_nonneg_right t3 hb.le
  rw [h1]
  nlinarith

/-- Against a null label in her old group the margin
$\beta/(8k)-(k+1)\tau_k\beta$ is at least $\beta/(20k)$. -/
theorem ValidDivRegime.null_margin_ge (h : ValidDivRegime k S beta) :
    beta / (20 * k) ≤ beta / (8 * k) - ((k : ℝ) + 1) * tau k * beta := by
  have hb := h.beta_pos
  have hk := h.k_pos
  have t2 := k_pow_mul_tau_le h.one_le (n := 2) (by norm_num)
  have t1 := k_pow_mul_tau_le h.one_le (n := 1) (by norm_num)
  rw [pow_one] at t1
  have key : ((k : ℝ) + 1) * tau k * beta * k ≤ 3 / 40 * beta := by
    have e : ((k : ℝ) + 1) * tau k * beta * k = ((k : ℝ) ^ 2 * tau k) * beta +
        ((k : ℝ) * tau k) * beta := by ring
    have := mul_le_mul_of_nonneg_right t2 hb.le
    have := mul_le_mul_of_nonneg_right t1 hb.le
    nlinarith
  have h1 : ((k : ℝ) + 1) * tau k * beta ≤ 3 / 40 * beta / k := by
    rw [le_div_iff₀ hk]; exact key
  have h2 : beta / (8 * k) - beta / (20 * k) = 3 / 40 * beta / k := by
    field_simp; ring
  linarith

/-- Against a label in a different old group the margin
$4\beta-(k+k^2)\tau_k\beta-\beta/(8k)$ is at least $\beta/(20k)$. -/
theorem ValidDivRegime.other_margin_ge (h : ValidDivRegime k S beta) :
    beta / (20 * k) ≤
      4 * beta - ((k : ℝ) + (k : ℝ) ^ 2) * tau k * beta - beta / (8 * k) := by
  have hb := h.beta_pos
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast h.two_le
  have t2 := k_pow_mul_tau_le h.one_le (n := 2) (by norm_num)
  have t1 := k_pow_mul_tau_le h.one_le (n := 1) (by norm_num)
  rw [pow_one] at t1
  have h8 : beta / (8 * k) ≤ beta / 16 :=
    div_le_div_of_nonneg_left hb.le (by norm_num) (by linarith)
  have h20 : beta / (20 * k) ≤ beta / 40 :=
    div_le_div_of_nonneg_left hb.le (by norm_num) (by linarith)
  have e : ((k : ℝ) + (k : ℝ) ^ 2) * tau k * beta =
      ((k : ℝ) * tau k) * beta + ((k : ℝ) ^ 2 * tau k) * beta := by ring
  have := mul_le_mul_of_nonneg_right t2 hb.le
  have := mul_le_mul_of_nonneg_right t1 hb.le
  nlinarith

/-- $\beta/(20k)>21\gamma$, so every outgoing margin of at least $\beta/(20k)$ exceeds
$20\gamma$ (line 128). -/
theorem ValidDivRegime.twentyone_gam_lt (h : ValidDivRegime k S beta) :
    21 * gam k beta < beta / (20 * k) := by
  have hb := h.beta_pos
  have hk := h.k_pos
  have hkx := k_mul_pinv_le k
  have hy := pinv_le k
  have hy0 := pinv_pos k
  rw [lt_div_iff₀ (by positivity), gam_eq]
  have h1 : (k : ℝ) * pinv k * pinv k ^ 2 ≤ 1 / 100000000 * 1 :=
    mul_le_mul hkx (pow_le_one₀ hy0.le (by linarith)) (by positivity) (by norm_num)
  have e : 21 * (beta * pinv k ^ 3) * (20 * k) = 420 * ((k : ℝ) * pinv k * pinv k ^ 2) * beta := by
    ring
  rw [e]
  have := mul_le_mul_of_nonneg_right h1 hb.le
  nlinarith

/-- At most $k$ group banks at constant rate $\gamma$ cost less than $\beta/4$. -/
theorem ValidDivRegime.banks_lt (h : ValidDivRegime k S beta) {n : ℕ} (hn : n ≤ k) :
    (n : ℝ) * gam k beta < beta / 4 := by
  have hb := h.beta_pos
  have hkx := k_mul_pinv_le k
  have hy := pinv_le k
  have hy0 := pinv_pos k
  have hnk : (n : ℝ) ≤ k := by exact_mod_cast hn
  have hg := h.gam_pos
  rw [gam_eq]
  have h1 : (k : ℝ) * pinv k * pinv k ^ 2 ≤ 1 / 100000000 * 1 :=
    mul_le_mul hkx (pow_le_one₀ hy0.le (by linarith)) (by positivity) (by norm_num)
  have h2 : (n : ℝ) * (beta * pinv k ^ 3) ≤ (k : ℝ) * (beta * pinv k ^ 3) :=
    mul_le_mul_of_nonneg_right hnk (by positivity)
  have e : (k : ℝ) * (beta * pinv k ^ 3) = ((k : ℝ) * pinv k * pinv k ^ 2) * beta := by ring
  have := mul_le_mul_of_nonneg_right h1 hb.le
  nlinarith

end BaseInequalities

/-! ## Leaving room for the new banks (lines 106–128)

The input of a division is a fractional plan on `m₀` recorded cells: `planRate ℓ c ≥ 0` is
the rate of label `ℓ` on cell `c`, and the rates leave the constant rate `S` unspent. Buyer
`i` values cell `c` at `cellVal i c` in units of her bank value, so the cells of a positive
buyer sum to `1`, and a null buyer values every cell at `0`. The label `ℓ` already holds
contents worth `preVal i ℓ` to buyer `i`. A constant rate `r` on a label thus adds exactly
`r` to its planned value in every positive row.

The matching `M₀` gives buyer `i` the label `M₀ i`, and the grouping `grp₀` of its pairs puts
label `ℓ` in the group of its holder `M₀.symm ℓ`. -/

section BaseGrants

variable {k m₀ : ℕ}

/-- The planned value of label `ℓ` for buyer `i` under the rates `rate`: the value of what the
label already holds plus $\int f\,dv_i$ in bank units. -/
noncomputable def plannedVal (rate cellVal : Fin k → Fin m₀ → ℝ) (preVal : Fin k → Fin k → ℝ)
    (i ℓ : Fin k) : ℝ :=
  preVal i ℓ + ∑ c, rate ℓ c * cellVal i c

/-- A constant rate `r ℓ` on top of `rate` adds `r ℓ` times the buyer's bank value. -/
theorem plannedVal_add_const (rate cellVal : Fin k → Fin m₀ → ℝ) (preVal : Fin k → Fin k → ℝ)
    (r : Fin k → ℝ) (i ℓ : Fin k) :
    plannedVal (fun ℓ c => rate ℓ c + r ℓ) cellVal preVal i ℓ =
      plannedVal rate cellVal preVal i ℓ + r ℓ * ∑ c, cellVal i c := by
  unfold plannedVal
  rw [Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun c _ => by ring

/-- The grouping after separating the null buyers: a positive buyer keeps her old group
(shifted by one), and all null buyers form the terminal group `0`. -/
def sepGroup (posB : Finset (Fin k)) (grp₀ : Fin k → ℕ) (i : Fin k) : ℕ :=
  if i ∈ posB then grp₀ i + 1 else 0

/-- The input of a division (Section 2, lines 90–96). -/
structure DivisionInput (k m₀ : ℕ) where
  /-- The constant rate left unspent by the plan. -/
  S : ℝ
  /-- The scale of the planned advantages. -/
  beta : ℝ
  /-- The rate of label `ℓ` on cell `c`. -/
  planRate : Fin k → Fin m₀ → ℝ
  /-- Buyer `i`'s value of cell `c`, in units of her bank value. -/
  cellVal : Fin k → Fin m₀ → ℝ
  /-- Buyer `i`'s value of the current contents of label `ℓ`, in the same units. -/
  preVal : Fin k → Fin k → ℝ
  /-- The open graph: buyer `i` still has to compare her share with label `ℓ`. -/
  openE : Fin k → Fin k → Prop
  /-- The given matching. -/
  M₀ : Fin k ≃ Fin k
  /-- The grouping of the pairs `(i, M₀ i)`. -/
  grp₀ : Fin k → ℕ
  /-- The buyers positive on the bank. -/
  posB : Finset (Fin k)
  regime : ValidDivRegime k S beta
  planRate_nonneg : ∀ ℓ c, 0 ≤ planRate ℓ c
  planRate_sum : ∀ c, ∑ ℓ, planRate ℓ c = 1 - S
  cellVal_nonneg : ∀ i c, 0 ≤ cellVal i c
  cellVal_sum : ∀ i ∈ posB, ∑ c, cellVal i c = 1
  cellVal_null : ∀ i ∉ posB, ∀ c, cellVal i c = 0
  M₀_open : ∀ i, openE i (M₀ i)
  /-- Planned shortfall at most $\tau_k\beta$ inside her group. -/
  shortfall_le : ∀ i ∈ posB, ∀ ℓ, openE i ℓ → grp₀ (M₀.symm ℓ) = grp₀ i →
    plannedVal planRate cellVal preVal i ℓ ≤
      plannedVal planRate cellVal preVal i (M₀ i) + tau k * beta
  /-- Advantage at least $4\beta$ over every open outside label. -/
  advantage_ge : ∀ i ∈ posB, ∀ ℓ, openE i ℓ → grp₀ (M₀.symm ℓ) ≠ grp₀ i →
    plannedVal planRate cellVal preVal i ℓ + 4 * beta ≤
      plannedVal planRate cellVal preVal i (M₀ i)
  /-- Buyers null on this bank already hold actual open favorites. -/
  null_favorite : ∀ i ∉ posB, ∀ ℓ, openE i ℓ → preVal i ℓ ≤ preVal i (M₀ i)
  /-- At least two groups after separating the null buyers, unless all buyers are null. -/
  two_groups : posB.Nonempty → 2 ≤ (Finset.univ.image (sepGroup posB grp₀)).card

namespace DivisionInput

variable (D : DivisionInput k m₀)

/-- The planned value of the input plan. -/
noncomputable def T (i ℓ : Fin k) : ℝ := plannedVal D.planRate D.cellVal D.preVal i ℓ

/-- The new group of buyer `i`. -/
def group (i : Fin k) : ℕ := sepGroup D.posB D.grp₀ i

/-- The new group of label `ℓ`, that of its holder under `M₀`. -/
def labelGroup (ℓ : Fin k) : ℕ := sepGroup D.posB D.grp₀ (D.M₀.symm ℓ)

/-- The groups after separating the null buyers. -/
def groupSet : Finset ℕ := Finset.univ.image (sepGroup D.posB D.grp₀)

/-- The number of groups, including the null group if it is nonempty. -/
def numGroups : ℕ := D.groupSet.card

/-- The number $r$ of positive groups $G_1,\dots,G_r$. -/
def numPosGroups : ℕ := (D.posB.image D.grp₀).card

theorem beta_pos : 0 < D.beta := D.regime.beta_pos

/-- The planned value of a group bank at constant rate $\gamma$ for buyer `i`. -/
noncomputable def bankVal (i : Fin k) : ℝ := ∑ c, gam k D.beta * D.cellVal i c

/-- A group bank is worth $\gamma$ to every positive buyer. -/
theorem bankVal_pos {i : Fin k} (hi : i ∈ D.posB) : D.bankVal i = gam k D.beta := by
  unfold bankVal
  rw [← Finset.mul_sum, D.cellVal_sum i hi, mul_one]

theorem group_pos {i : Fin k} (hi : i ∈ D.posB) : D.group i = D.grp₀ i + 1 := by
  simp [group, sepGroup, hi]

theorem group_null {i : Fin k} (hi : i ∉ D.posB) : D.group i = 0 := by
  simp [group, sepGroup, hi]

theorem T_null {i : Fin k} (hi : i ∉ D.posB) (ℓ : Fin k) : D.T i ℓ = D.preVal i ℓ := by
  simp [T, plannedVal, D.cellVal_null i hi]

theorem numGroups_le : D.numGroups ≤ k := by
  unfold numGroups groupSet
  exact (Finset.card_image_le).trans (by simp)

theorem groupSet_eq : D.groupSet =
    (D.posB.image D.grp₀).image (· + 1) ∪ D.posBᶜ.image (fun _ => 0) := by
  ext a
  simp only [groupSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_compl, sepGroup]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i ∈ D.posB
    · left; exact ⟨D.grp₀ i, ⟨i, hi, rfl⟩, by simp [hi]⟩
    · right; exact ⟨i, hi, by simp [hi]⟩
  · rintro (⟨b, ⟨i, hi, rfl⟩, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, by simp [hi]⟩
    · exact ⟨i, by simp [hi]⟩

/-- The groups are the $r$ positive groups and, if some buyer is null, one null group. -/
theorem numGroups_eq :
    D.numGroups = D.numPosGroups + if D.posBᶜ.Nonempty then 1 else 0 := by
  unfold numGroups numPosGroups
  rw [groupSet_eq, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (add_left_injective 1)]
    congr 1
    split_ifs with hne
    · rw [Finset.image_const hne]; rfl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; rfl
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_image] at ha hb
    obtain ⟨b, -, rfl⟩ := ha
    obtain ⟨_, -, hb⟩ := hb
    omega

/-- A division with a positive buyer has at least one positive group. -/
theorem numPosGroups_pos (h : D.posB.Nonempty) : 1 ≤ D.numPosGroups :=
  Finset.card_pos.mpr (h.image _)

end DivisionInput

/-- The rematching of the positive buyers within their respective groups by maximum planned
value, with its least nonnegative supporting credits (Section 1). We record what the
construction of Section 1 guarantees: the new matching loses at most $k\tau_k\beta$ per buyer,
and its credits are at most $k^2\tau_k\beta$ on positive labels. -/
structure Rematch (D : DivisionInput k m₀) where
  /-- The new matching. -/
  M₁ : Fin k ≃ Fin k
  /-- The supporting credits. -/
  cred : Fin k → ℝ
  M₁_open : ∀ i, D.openE i (M₁ i)
  /-- The null buyers are frozen with their labels. -/
  null_fixed : ∀ i ∉ D.posB, M₁ i = D.M₀ i
  /-- A positive buyer is rematched to a positive label of her old group. -/
  pos_label : ∀ i ∈ D.posB, D.M₀.symm (M₁ i) ∈ D.posB
  same_group : ∀ i ∈ D.posB, D.grp₀ (D.M₀.symm (M₁ i)) = D.grp₀ i
  loss_le : ∀ i ∈ D.posB, D.T i (D.M₀ i) ≤ D.T i (M₁ i) + k * tau k * D.beta
  cred_nonneg : ∀ ℓ, D.M₀.symm ℓ ∈ D.posB → 0 ≤ cred ℓ
  cred_le : ∀ ℓ, D.M₀.symm ℓ ∈ D.posB → cred ℓ ≤ (k : ℝ) ^ 2 * tau k * D.beta
  /-- The credits support the new matching inside each positive group. -/
  support : ∀ i ∈ D.posB, ∀ ℓ, D.openE i ℓ → D.M₀.symm ℓ ∈ D.posB →
    D.grp₀ (D.M₀.symm ℓ) = D.grp₀ i → D.T i ℓ + cred ℓ ≤ D.T i (M₁ i) + cred (M₁ i)

namespace Rematch

variable {D : DivisionInput k m₀} (R : Rematch D)

/-- The constant rate added to label `ℓ`: its credit plus $\beta/(8k)$ on a positive label,
nothing on a null label. -/
noncomputable def add (ℓ : Fin k) : ℝ :=
  if D.M₀.symm ℓ ∈ D.posB then R.cred ℓ + D.beta / (8 * k) else 0

/-- The rates after the additions. -/
noncomputable def rate₁ (ℓ : Fin k) (c : Fin m₀) : ℝ := D.planRate ℓ c + R.add ℓ

/-- The planned values after the additions. -/
noncomputable def val₁ (i ℓ : Fin k) : ℝ := plannedVal R.rate₁ D.cellVal D.preVal i ℓ

/-- The new matching respects the new groups. -/
theorem labelGroup_M₁ (i : Fin k) : D.labelGroup (R.M₁ i) = D.group i := by
  by_cases hi : i ∈ D.posB
  · simp [DivisionInput.labelGroup, DivisionInput.group, sepGroup, hi, R.pos_label i hi,
      R.same_group i hi]
  · simp [DivisionInput.labelGroup, DivisionInput.group, R.null_fixed i hi]

theorem add_pos_label {ℓ : Fin k} (hℓ : D.M₀.symm ℓ ∈ D.posB) :
    R.add ℓ = R.cred ℓ + D.beta / (8 * k) := by
  simp [add, hℓ]

theorem add_null_label {ℓ : Fin k} (hℓ : D.M₀.symm ℓ ∉ D.posB) : R.add ℓ = 0 := by
  simp [add, hℓ]

theorem add_nonneg (ℓ : Fin k) : 0 ≤ R.add ℓ := by
  have hb := D.beta_pos
  have hk := D.regime.k_pos
  by_cases hℓ : D.M₀.symm ℓ ∈ D.posB
  · rw [R.add_pos_label hℓ]
    have := R.cred_nonneg ℓ hℓ
    have : 0 ≤ D.beta / (8 * k) := by positivity
    linarith
  · rw [R.add_null_label hℓ]

theorem add_le (ℓ : Fin k) : R.add ℓ ≤ (k : ℝ) ^ 2 * tau k * D.beta + D.beta / (8 * k) := by
  have hb := D.beta_pos
  have hk := D.regime.k_pos
  have ht := tau_pos D.regime.one_le
  by_cases hℓ : D.M₀.symm ℓ ∈ D.posB
  · rw [R.add_pos_label hℓ]
    have := R.cred_le ℓ hℓ
    linarith
  · rw [R.add_null_label hℓ]
    positivity

/-- The credits and the additions cost less than $\beta/4$ in total (line 111). -/
theorem sum_add_lt : ∑ ℓ, R.add ℓ < D.beta / 4 := by
  have h1 : ∑ ℓ, R.add ℓ ≤ ∑ _ℓ : Fin k, ((k : ℝ) ^ 2 * tau k * D.beta + D.beta / (8 * k)) :=
    Finset.sum_le_sum fun ℓ _ => R.add_le ℓ
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  exact lt_of_le_of_lt h1 D.regime.additions_lt

theorem val₁_eq (i ℓ : Fin k) :
    R.val₁ i ℓ = D.T i ℓ + R.add ℓ * ∑ c, D.cellVal i c :=
  plannedVal_add_const D.planRate D.cellVal D.preVal R.add i ℓ

theorem val₁_pos {i : Fin k} (hi : i ∈ D.posB) (ℓ : Fin k) : R.val₁ i ℓ = D.T i ℓ + R.add ℓ := by
  rw [R.val₁_eq, D.cellVal_sum i hi, mul_one]

theorem val₁_null {i : Fin k} (hi : i ∉ D.posB) (ℓ : Fin k) : R.val₁ i ℓ = D.preVal i ℓ := by
  rw [R.val₁_eq, D.T_null hi]
  simp [D.cellVal_null i hi]

/-- Each positive buyer now holds a planned favorite in her group (line 112). -/
theorem favorite_in_group {i ℓ : Fin k} (hi : i ∈ D.posB) (hℓ : D.openE i ℓ)
    (hg : D.labelGroup ℓ = D.group i) : R.val₁ i ℓ ≤ R.val₁ i (R.M₁ i) := by
  have hpos : D.M₀.symm ℓ ∈ D.posB := by
    by_contra hn
    simp [DivisionInput.labelGroup, DivisionInput.group, sepGroup, hn, hi] at hg
  have hgrp : D.grp₀ (D.M₀.symm ℓ) = D.grp₀ i := by
    simpa [DivisionInput.labelGroup, DivisionInput.group, sepGroup, hpos, hi] using hg
  rw [R.val₁_pos hi, R.val₁_pos hi, R.add_pos_label hpos, R.add_pos_label (R.pos_label i hi)]
  have := R.support i hi ℓ hℓ hpos hgrp
  linarith

/-- Against a null label in her old group the margin is at least
$\beta/(8k)-(k+1)\tau_k\beta$ (line 113). -/
theorem margin_null_label {i ℓ : Fin k} (hi : i ∈ D.posB) (hℓ : D.openE i ℓ)
    (hnull : D.M₀.symm ℓ ∉ D.posB) (hg : D.grp₀ (D.M₀.symm ℓ) = D.grp₀ i) :
    R.val₁ i ℓ + (D.beta / (8 * k) - ((k : ℝ) + 1) * tau k * D.beta) ≤
      R.val₁ i (R.M₁ i) := by
  rw [R.val₁_pos hi, R.val₁_pos hi, R.add_null_label hnull,
    R.add_pos_label (R.pos_label i hi)]
  have h1 := D.shortfall_le i hi ℓ hℓ hg
  have h2 := R.loss_le i hi
  have h3 := R.cred_nonneg _ (R.pos_label i hi)
  change D.T i ℓ ≤ D.T i (D.M₀ i) + tau k * D.beta at h1
  linarith

/-- Against a label in a different old group the margin is at least
$4\beta-(k+k^2)\tau_k\beta-\beta/(8k)$ (lines 114–115). -/
theorem margin_other_group {i ℓ : Fin k} (hi : i ∈ D.posB) (hℓ : D.openE i ℓ)
    (hg : D.grp₀ (D.M₀.symm ℓ) ≠ D.grp₀ i) :
    R.val₁ i ℓ + (4 * D.beta - ((k : ℝ) + (k : ℝ) ^ 2) * tau k * D.beta - D.beta / (8 * k)) ≤
      R.val₁ i (R.M₁ i) := by
  rw [R.val₁_pos hi, R.val₁_pos hi, R.add_pos_label (R.pos_label i hi)]
  have h1 := D.advantage_ge i hi ℓ hℓ hg
  have h2 := R.loss_le i hi
  have h3 := R.cred_nonneg _ (R.pos_label i hi)
  have h4 := R.add_le ℓ
  have h5 : 0 ≤ D.beta / (8 * k) := div_nonneg D.beta_pos.le (by positivity)
  change D.T i ℓ + 4 * D.beta ≤ D.T i (D.M₀ i) at h1
  linarith

/-- Every outgoing margin in a positive row is at least $\beta/(20k)$ (line 116). -/
theorem margin_outgoing {i ℓ : Fin k} (hi : i ∈ D.posB) (hℓ : D.openE i ℓ)
    (hg : D.labelGroup ℓ ≠ D.group i) :
    R.val₁ i ℓ + D.beta / (20 * k) ≤ R.val₁ i (R.M₁ i) := by
  by_cases hold : D.grp₀ (D.M₀.symm ℓ) = D.grp₀ i
  · have hnull : D.M₀.symm ℓ ∉ D.posB := by
      intro hpos
      exact hg (by simp [DivisionInput.labelGroup, DivisionInput.group, sepGroup, hpos, hi, hold])
    have := R.margin_null_label hi hℓ hnull hold
    have := D.regime.null_margin_ge
    linarith
  · have := R.margin_other_group hi hℓ hold
    have := D.regime.other_margin_ge
    linarith

/-- Hence every outgoing margin in a positive row exceeds $20\gamma$. -/
theorem margin_outgoing_gt {i ℓ : Fin k} (hi : i ∈ D.posB) (hℓ : D.openE i ℓ)
    (hg : D.labelGroup ℓ ≠ D.group i) :
    R.val₁ i ℓ + 20 * gam k D.beta < R.val₁ i (R.M₁ i) := by
  have := R.margin_outgoing hi hℓ hg
  have := D.regime.twentyone_gam_lt
  have := D.regime.gam_pos
  linarith

/-! ### The base grants

Each group bank receives the constant rate $\gamma$. On a restart the constant rate `opt` is
set aside for the options (`opt = 0` on a first attempt). The remaining balance is divided
equally among all labels. -/

/-- The equal share of the remaining balance given to every label. -/
noncomputable def share (opt : ℝ) : ℝ :=
  (D.S - ∑ ℓ, R.add ℓ - D.numGroups * gam k D.beta - opt) / k

/-- The base grant of label `ℓ` on cell `c`. -/
noncomputable def labelFrac (opt : ℝ) (ℓ : Fin k) (c : Fin m₀) : ℝ := R.rate₁ ℓ c + R.share opt

/-- The colors of the base grants: the `k` labels, one bank per group, and the reserve set
aside for the options. -/
abbrev Color (D : DivisionInput k m₀) := Fin k ⊕ D.groupSet ⊕ Unit

/-- The fraction of each color on each cell. -/
noncomputable def colorFrac (opt : ℝ) : Color D → Fin m₀ → ℝ
  | Sum.inl ℓ, c => R.labelFrac opt ℓ c
  | Sum.inr (Sum.inl _), _ => gam k D.beta
  | Sum.inr (Sum.inr _), _ => opt

/-- The planned values under the base grants. -/
noncomputable def baseVal (opt : ℝ) (i ℓ : Fin k) : ℝ :=
  plannedVal (R.labelFrac opt) D.cellVal D.preVal i ℓ

variable {opt : ℝ}

/-- The remaining balance is positive, so every label receives a positive share. -/
theorem share_pos (hopt : opt ≤ D.S / 4) : 0 < R.share opt := by
  have hk := D.regime.k_pos
  have h1 := R.sum_add_lt
  have h2 := D.regime.banks_lt D.numGroups_le
  have h3 := D.regime.beta_le
  have h4 := D.beta_pos
  unfold share
  apply div_pos _ hk
  linarith

/-- What remains for the equal division exceeds $S-\beta/2-\mathrm{opt}\ge S/4$. -/
theorem remaining_balance_gt :
    D.S - D.beta / 2 - opt < k * R.share opt := by
  have hk := D.regime.k_pos
  have h1 := R.sum_add_lt
  have h2 := D.regime.banks_lt D.numGroups_le
  unfold share
  rw [mul_div_cancel₀ _ hk.ne']
  linarith

theorem labelFrac_nonneg (hopt : opt ≤ D.S / 4) (ℓ : Fin k) (c : Fin m₀) :
    0 ≤ R.labelFrac opt ℓ c := by
  unfold labelFrac rate₁
  have := D.planRate_nonneg ℓ c
  have := R.add_nonneg ℓ
  have := R.share_pos hopt
  linarith

/-- All color fractions are nonnegative. -/
theorem colorFrac_nonneg (hopt0 : 0 ≤ opt) (hopt : opt ≤ D.S / 4) (col : Color D)
    (c : Fin m₀) : 0 ≤ R.colorFrac opt col c := by
  rcases col with ℓ | _ | _
  · exact R.labelFrac_nonneg hopt ℓ c
  · exact D.regime.gam_pos.le
  · exact hopt0

/-- The color fractions sum to one on every cell. -/
theorem colorFrac_sum (opt : ℝ) (c : Fin m₀) : ∑ col, R.colorFrac opt col c = 1 := by
  have hk : (k : ℝ) ≠ 0 := D.regime.k_pos.ne'
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [colorFrac, labelFrac, rate₁, Finset.sum_add_distrib, D.planRate_sum c,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_coe, Fintype.card_unit,
    nsmul_eq_mul, Nat.cast_one, one_mul]
  unfold share DivisionInput.numGroups
  field_simp
  ring

theorem baseVal_eq (i ℓ : Fin k) :
    R.baseVal opt i ℓ = R.val₁ i ℓ + R.share opt * ∑ c, D.cellVal i c :=
  plannedVal_add_const R.rate₁ D.cellVal D.preVal (fun _ => R.share opt) i ℓ

theorem baseVal_pos {i : Fin k} (hi : i ∈ D.posB) (ℓ : Fin k) :
    R.baseVal opt i ℓ = R.val₁ i ℓ + R.share opt := by
  rw [R.baseVal_eq, D.cellVal_sum i hi, mul_one]

/-- Null buyers see no change. -/
theorem baseVal_null {i : Fin k} (hi : i ∉ D.posB) (ℓ : Fin k) :
    R.baseVal opt i ℓ = D.preVal i ℓ := by
  rw [R.baseVal_eq, R.val₁_null hi]
  simp [D.cellVal_null i hi]

/-- The equal division preserves all pairwise label differences in every positive row. -/
theorem baseVal_sub {i : Fin k} (hi : i ∈ D.posB) (ℓ ℓ' : Fin k) :
    R.baseVal opt i ℓ - R.baseVal opt i ℓ' = R.val₁ i ℓ - R.val₁ i ℓ' := by
  rw [R.baseVal_pos hi, R.baseVal_pos hi]; ring

theorem base_favorite_in_group {i ℓ : Fin k} (hi : i ∈ D.posB) (hℓ : D.openE i ℓ)
    (hg : D.labelGroup ℓ = D.group i) : R.baseVal opt i ℓ ≤ R.baseVal opt i (R.M₁ i) := by
  rw [R.baseVal_pos hi, R.baseVal_pos hi]
  have := R.favorite_in_group hi hℓ hg
  linarith

theorem base_margin_outgoing {i ℓ : Fin k} (hi : i ∈ D.posB) (hℓ : D.openE i ℓ)
    (hg : D.labelGroup ℓ ≠ D.group i) :
    R.baseVal opt i ℓ + D.beta / (20 * k) ≤ R.baseVal opt i (R.M₁ i) := by
  rw [R.baseVal_pos hi, R.baseVal_pos hi]
  have := R.margin_outgoing hi hℓ hg
  linarith

/-- The outgoing margins exceed $20\gamma$ (line 128). -/
theorem base_margin_gt {i ℓ : Fin k} (hi : i ∈ D.posB) (hℓ : D.openE i ℓ)
    (hg : D.labelGroup ℓ ≠ D.group i) :
    R.baseVal opt i ℓ + 20 * D.bankVal i < R.baseVal opt i (R.M₁ i) := by
  rw [R.baseVal_pos hi, R.baseVal_pos hi, D.bankVal_pos hi]
  have := R.margin_outgoing_gt hi hℓ hg
  linarith

/-- Null buyers keep their actual open favorites. -/
theorem base_null_favorite {i ℓ : Fin k} (hi : i ∉ D.posB) (hℓ : D.openE i ℓ) :
    R.baseVal opt i ℓ ≤ R.baseVal opt i (R.M₁ i) := by
  rw [R.baseVal_null hi, R.baseVal_null hi, R.null_fixed i hi]
  exact D.null_favorite i hi ℓ hℓ

/-- On a restart with `p ≤ k` positive buyers, the options use the constant rate
$2p\lambda\le S/4$. -/
theorem restart_opt_valid {p : ℕ} (hp : p ≤ k) :
    0 ≤ 2 * (p : ℝ) * lam k ∧ 2 * (p : ℝ) * lam k ≤ D.S / 4 :=
  ⟨by have := lam_pos k; positivity, (D.regime.options_rate_lt hp).le⟩

/-- **Leaving room for the new banks** (lines 106–128). With the options reserve `opt`
(`0` on a first attempt, $2p\lambda$ on a restart), the base grants are nonnegative color
fractions summing to one on every cell. The credits and additions cost less than $\beta/4$,
and there are at most `k` group banks. Each positive buyer holds a planned favorite among the
open labels of her group, and her margin against every open label outside her group is at
least $\beta/(20k)$, which exceeds $20\gamma$, i.e. $20$ times the value of a group bank.
Null buyers see no change and keep their actual open favorites. -/
theorem baseGrants_spec (hopt0 : 0 ≤ opt) (hopt : opt ≤ D.S / 4) :
    (∀ col c, 0 ≤ R.colorFrac opt col c) ∧
    (∀ c, ∑ col, R.colorFrac opt col c = 1) ∧
    ∑ ℓ, R.add ℓ < D.beta / 4 ∧
    D.numGroups ≤ k ∧
    (∀ i ∈ D.posB, ∀ ℓ, D.openE i ℓ → D.labelGroup ℓ = D.group i →
      R.baseVal opt i ℓ ≤ R.baseVal opt i (R.M₁ i)) ∧
    (∀ i ∈ D.posB, ∀ ℓ, D.openE i ℓ → D.labelGroup ℓ ≠ D.group i →
      R.baseVal opt i ℓ + D.beta / (20 * k) ≤ R.baseVal opt i (R.M₁ i) ∧
      R.baseVal opt i ℓ + 20 * D.bankVal i < R.baseVal opt i (R.M₁ i)) ∧
    (∀ i ∈ D.posB, D.bankVal i = gam k D.beta) ∧
    (∀ i ∉ D.posB, ∀ ℓ, R.baseVal opt i ℓ = D.preVal i ℓ) ∧
    (∀ i ∉ D.posB, ∀ ℓ, D.openE i ℓ → R.baseVal opt i ℓ ≤ R.baseVal opt i (R.M₁ i)) :=
  ⟨R.colorFrac_nonneg hopt0 hopt, R.colorFrac_sum opt, R.sum_add_lt, D.numGroups_le,
    fun _ hi _ hℓ hg => R.base_favorite_in_group hi hℓ hg,
    fun _ hi _ hℓ hg => ⟨R.base_margin_outgoing hi hℓ hg, R.base_margin_gt hi hℓ hg⟩,
    fun _ hi => D.bankVal_pos hi,
    fun _ hi ℓ => R.baseVal_null hi ℓ,
    fun _ hi _ hℓ => R.base_null_favorite hi hℓ⟩

end Rematch

end BaseGrants

/-! ## Dot-notation versions of the regime-free facts -/

theorem ValidDivRegime.lam_pos {k : ℕ} {S beta : ℝ} (_h : ValidDivRegime k S beta) :
    0 < lam k :=
  _root_.LeanAlmostCubic.Section2.lam_pos k

theorem ValidDivRegime.lam_lt {k : ℕ} {S beta : ℝ} (_h : ValidDivRegime k S beta) :
    lam k < 1 / 1000 :=
  _root_.LeanAlmostCubic.Section2.lam_lt k

end LeanAlmostCubic.Section2
