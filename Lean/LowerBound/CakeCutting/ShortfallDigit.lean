import CakeCutting.Prerequisites

namespace CakeCutting.ShortfallDigit

open Finset

/-- Data and hypotheses for ONE pair `a1, a2` of agents with identical valuations and sign
`σ = ±1` (the positive pair has `σ = 1`, the negative pair `σ = -1`).

* `len r ≤ L` for every agent, and every agent of the set `U` (≥ 3 "uniform" agents) has `len = L`.
* The common valuation of the pair is `val r = len r + σ μ χ r + e r`, where `μ` is the transfer
  amount (`μ = 0` or `μ ≥ w`), `χ r ∈ {-1,0,1}` records the (at most two) agents involved in the
  transfer and `|e r| ≤ t` is an error, with `2 t < w`.
* `onePos`: at most one agent receives a positive transfer term (`σ χ r > 0`); this is why the two
  identical agents `a1 ≠ a2` cannot both own it.
* `ef`: both `a1` and `a2` are envy-free, i.e. value their own share at least as much as any
  other share (in particular as each other's, so their values coincide). -/
structure PairData (α : Type*) [Fintype α] [DecidableEq α] where
  len : α → ℝ
  L : ℝ
  U : Finset α
  σ : ℝ
  μ : ℝ
  t : ℝ
  w : ℝ
  χ : α → ℤ
  e : α → ℝ
  a1 : α
  a2 : α
  hU : 3 ≤ U.card
  len_U : ∀ u ∈ U, len u = L
  len_le : ∀ r, len r ≤ L
  hσ : σ = 1 ∨ σ = -1
  hμ0 : 0 ≤ μ
  hμw : 0 < μ → w ≤ μ
  ht : 0 ≤ t
  h2t : 2 * t < w
  hχ : ∀ r, χ r = -1 ∨ χ r = 0 ∨ χ r = 1
  χ_card : (univ.filter (fun r => χ r ≠ 0)).card ≤ 2
  he : ∀ r, |e r| ≤ t
  ne12 : a1 ≠ a2
  onePos : ∀ r s, 0 < σ * (χ r : ℝ) → 0 < σ * (χ s : ℝ) → r = s
  ef1 : ∀ r, len r + σ * μ * χ r + e r ≤ len a1 + σ * μ * χ a1 + e a1
  ef2 : ∀ r, len r + σ * μ * χ r + e r ≤ len a2 + σ * μ * χ a2 + e a2

variable {α : Type*} [Fintype α] [DecidableEq α]

namespace PairData

/-- The common valuation of the pair. -/
def val (S : PairData α) (r : α) : ℝ := S.len r + S.σ * S.μ * S.χ r + S.e r

/-- The two members of the pair have equal values (mutual envy-freeness). -/
lemma val_eq (S : PairData α) : S.val S.a1 = S.val S.a2 := by
  apply le_antisymm
  · exact S.ef2 S.a1
  · exact S.ef1 S.a2

lemma sigma_chi_cases (S : PairData α) (r : α) :
    S.σ * (S.χ r : ℝ) = -1 ∨ S.σ * (S.χ r : ℝ) = 0 ∨ S.σ * (S.χ r : ℝ) = 1 := by
  rcases S.hσ with h | h <;> rcases S.hχ r with h' | h' | h' <;> simp [h, h']

/-- (Paper: "the shortfall determines the digit", step 1) Each member of the pair values its own
share at most `L + t`, since at most one of two identical agents owns the positive term. -/
theorem val_le (S : PairData α) : S.val S.a1 ≤ S.L + S.t ∧ S.val S.a2 ≤ S.L + S.t := by
  have key : ∀ a, S.σ * (S.χ a : ℝ) ≤ 0 → S.val a ≤ S.L + S.t := by
    intro a ha
    have h1 : S.σ * S.μ * (S.χ a : ℝ) ≤ 0 := by
      have : S.σ * S.μ * (S.χ a : ℝ) = S.μ * (S.σ * (S.χ a : ℝ)) := by ring
      rw [this]; exact mul_nonpos_of_nonneg_of_nonpos S.hμ0 ha
    have := S.len_le a
    have := (abs_le.mp (S.he a)).2
    unfold val; linarith
  have : S.σ * (S.χ S.a1 : ℝ) ≤ 0 ∨ S.σ * (S.χ S.a2 : ℝ) ≤ 0 := by
    by_contra h
    push Not at h
    exact S.ne12 (S.onePos _ _ h.1 h.2)
  rcases this with h | h
  · have := key _ h
    exact ⟨this, S.val_eq ▸ this⟩
  · have := key _ h
    exact ⟨S.val_eq ▸ this, this⟩

/-- There is a uniform agent not involved in the transfer (`χ u = 0`). -/
lemma exists_uniform_zero (S : PairData α) : ∃ u ∈ S.U, S.χ u = 0 := by
  by_contra h
  push Not at h
  have : S.U ⊆ univ.filter (fun r => S.χ r ≠ 0) := fun u hu => by simpa using h u hu
  have := card_le_card this
  have := S.hU
  have := S.χ_card
  omega

/-- (Paper: step 2) Each member of the pair values its own share at least `L - t`, by
envy-freeness towards an uninvolved uniform agent. -/
theorem le_val (S : PairData α) : S.L - S.t ≤ S.val S.a1 ∧ S.L - S.t ≤ S.val S.a2 := by
  obtain ⟨u, hu, hχu⟩ := S.exists_uniform_zero
  have hv : S.val u ≥ S.L - S.t := by
    have := (abs_le.mp (S.he u)).1
    unfold val; rw [S.len_U u hu, hχu]; simp; linarith
  exact ⟨le_trans hv (S.ef1 u), le_trans hv (S.ef2 u)⟩

/-- (Paper: step 3a) When the transfer is significant (`μ > 0`), no agent with a positive term
exists: otherwise its value exceeds `L + t`, contradicting the bound on the pair's value (this holds
for any agent of full length `L`, in particular every uniform agent; the statement is for `u ∈ U`). -/
theorem uniform_not_pos (S : PairData α) (hμ : 0 < S.μ) :
    ∀ u ∈ S.U, ¬ 0 < S.σ * (S.χ u : ℝ) := by
  intro u hu hpos
  have h1 : S.σ * (S.χ u : ℝ) = 1 := by
    rcases S.sigma_chi_cases u with h | h | h <;> [linarith; linarith; exact h]
  have hw := S.hμw hμ
  have h2t := S.h2t
  have hb := (abs_le.mp (S.he u)).1
  have hle := S.val_le.1
  have hef := S.ef1 u
  have : S.σ * S.μ * (S.χ u : ℝ) = S.μ := by
    have : S.σ * S.μ * (S.χ u : ℝ) = S.μ * (S.σ * (S.χ u : ℝ)) := by ring
    rw [this, h1]; ring
  have hv : S.val u = S.L + S.μ + S.e u := by
    unfold PairData.val; rw [S.len_U u hu, this]
  have := S.val_le.1
  unfold PairData.val at this
  unfold PairData.val at hv
  linarith

/-- (Paper: step 3b) When `μ > 0`, a paired agent never has a negative term (`σ χ < 0`). -/
theorem pair_not_neg (S : PairData α) (hμ : 0 < S.μ) :
    ¬ S.σ * (S.χ S.a1 : ℝ) < 0 ∧ ¬ S.σ * (S.χ S.a2 : ℝ) < 0 := by
  have hw := S.hμw hμ
  have h2t := S.h2t
  have hlo := S.le_val
  have hlen1 := S.len_le S.a1
  have hlen2 := S.len_le S.a2
  have e1 := (abs_le.mp (S.he S.a1)).2
  have e2 := (abs_le.mp (S.he S.a2)).2
  constructor
  · intro h
    have h1 : S.σ * (S.χ S.a1 : ℝ) = -1 := by
      rcases S.sigma_chi_cases S.a1 with h' | h' | h' <;> [exact h'; linarith; linarith]
    have : S.σ * S.μ * (S.χ S.a1 : ℝ) = -S.μ := by
      have : S.σ * S.μ * (S.χ S.a1 : ℝ) = S.μ * (S.σ * (S.χ S.a1 : ℝ)) := by ring
      rw [this, h1]; ring
    have h3 := hlo.1
    unfold PairData.val at h3
    rw [this] at h3
    linarith
  · intro h
    have h1 : S.σ * (S.χ S.a2 : ℝ) = -1 := by
      rcases S.sigma_chi_cases S.a2 with h' | h' | h' <;> [exact h'; linarith; linarith]
    have : S.σ * S.μ * (S.χ S.a2 : ℝ) = -S.μ := by
      have : S.σ * S.μ * (S.χ S.a2 : ℝ) = S.μ * (S.σ * (S.χ S.a2 : ℝ)) := by ring
      rw [this, h1]; ring
    have h3 := hlo.2
    unfold PairData.val at h3
    rw [this] at h3
    linarith

/-- The shortfall target `b a`: `μ` if the agent owns the positive term, `0` otherwise. -/
noncomputable def b (S : PairData α) (a : α) : ℝ := if 0 < S.σ * (S.χ a : ℝ) then S.μ else 0

lemma term_eq (S : PairData α) (a : α) (hnn : S.μ = 0 ∨ ¬ S.σ * (S.χ a : ℝ) < 0) :
    S.σ * S.μ * (S.χ a : ℝ) = S.b a := by
  have hm : S.σ * S.μ * (S.χ a : ℝ) = S.μ * (S.σ * (S.χ a : ℝ)) := by ring
  rcases hnn with h | h
  · unfold b; rw [hm, h]; simp
  · unfold b
    rw [hm]
    rcases S.sigma_chi_cases a with h' | h' | h'
    · exact absurd (by linarith) h
    · rw [h']; simp
    · rw [h']; simp

/-- (Paper: step 4) Shortfall estimate: for each member `a` of the pair,
`|(L - len a) - b a| ≤ 2 t`, where `b a = μ` if `a` owns the positive term and `0` otherwise. -/
theorem shortfall_le (S : PairData α) :
    |(S.L - S.len S.a1) - S.b S.a1| ≤ 2 * S.t ∧ |(S.L - S.len S.a2) - S.b S.a2| ≤ 2 * S.t := by
  have hlo := S.le_val
  have hhi := S.val_le
  have e1 := abs_le.mp (S.he S.a1)
  have e2 := abs_le.mp (S.he S.a2)
  have hnn : S.μ = 0 ∨ 0 < S.μ := S.hμ0.eq_or_lt.imp Eq.symm id
  have n1 : S.μ = 0 ∨ ¬ S.σ * (S.χ S.a1 : ℝ) < 0 :=
    hnn.imp id (fun h => (S.pair_not_neg h).1)
  have n2 : S.μ = 0 ∨ ¬ S.σ * (S.χ S.a2 : ℝ) < 0 :=
    hnn.imp id (fun h => (S.pair_not_neg h).2)
  have t1 := S.term_eq _ n1
  have t2 := S.term_eq _ n2
  have v1 : S.val S.a1 = S.len S.a1 + S.b S.a1 + S.e S.a1 := by unfold val; rw [t1]
  have v2 : S.val S.a2 = S.len S.a2 + S.b S.a2 + S.e S.a2 := by unfold val; rw [t2]
  constructor <;> rw [abs_le] <;> constructor <;> linarith [hlo.1, hlo.2, hhi.1, hhi.2]

/-- (Paper: summation) If every agent's shortfall `L - len a` is within `2t` of `b a`, the total
shortfall is within `2 n t` of `Σ b`, `n` the number of agents. -/
theorem sum_shortfall {α : Type*} [Fintype α] (len b : α → ℝ) (L t : ℝ)
    (h : ∀ a, |(L - len a) - b a| ≤ 2 * t) :
    |(∑ a, (L - len a)) - ∑ a, b a| ≤ 2 * (Fintype.card α) * t := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ a, ((L - len a) - b a)| ≤ ∑ a, |(L - len a) - b a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : α, 2 * t := Finset.sum_le_sum (fun a _ => h a)
    _ = 2 * (Fintype.card α) * t := by simp [Finset.sum_const, Finset.card_univ]; ring

/-- (Paper: digit) If the total `S = Σ b` equals `(c + B m) w` with `0 ≤ c < B` integers, then the
integer coefficient has last digit `c` modulo `B`. -/
theorem digit_emod (B c m : ℤ) (hc0 : 0 ≤ c) (hcB : c < B) : (c + B * m) % B = c := by
  have : (c + B * m) % B = c % B := by simp [Int.add_mul_emod_self_left]
  rw [this]; exact Int.emod_eq_of_lt hc0 hcB

/-- (Paper: digit conclusion) If `Σ b = (c + B m) w` with `c ∈ {c0, 2 c0}`, `0 ≤ c0`, `2 c0 < B`,
then the integer `k` with `Σ b = k w` (unique when `w ≠ 0`) has `k mod B = c`, i.e. `Σ b` has
last digit `c` in base `B` (in units of `w`). -/
theorem digit_of_sum {α : Type*} [Fintype α] (b : α → ℝ) (w : ℝ) (B c0 c m : ℤ)
    (hc0 : 0 ≤ c0) (hB : 2 * c0 < B) (hc : c = c0 ∨ c = 2 * c0)
    (hS : ∑ a, b a = ((c + B * m : ℤ) : ℝ) * w) :
    ∃ k : ℤ, ∑ a, b a = (k : ℝ) * w ∧ k % B = c := by
  have hc1 : 0 ≤ c ∧ c < B := by
    rcases hc with rfl | rfl <;> constructor <;> omega
  exact ⟨c + B * m, hS, digit_emod B c m hc1.1 hc1.2⟩

end PairData

end CakeCutting.ShortfallDigit

-- SUMMARY:
-- PairData: setup structure (one pair, sign σ, uniform set U, transfer μ, error t, labels χ).
-- PairData.val_eq: the two pair members have equal values.
-- PairData.val_le: (1) own value ≤ L + t.
-- PairData.exists_uniform_zero: a uniform agent with χ = 0 exists.
-- PairData.le_val: (2) own value ≥ L - t.
-- PairData.uniform_not_pos: (3a) if μ>0, no uniform agent has σχ>0.
-- PairData.pair_not_neg: (3b) if μ>0, no pair member has σχ<0.
-- PairData.shortfall_le: (4) |(L - len a_m) - b_m| ≤ 2t, b_m = μ if σχ a_m > 0 else 0.
-- PairData.sum_shortfall: total shortfall within 2 n t of Σ b.
-- PairData.digit_emod: (c + B m) mod B = c for 0 ≤ c < B.
-- PairData.digit_of_sum: Σ b = (c + B m) w with c ∈ {c0, 2c0} gives last digit c.
