import Cake.Cubic.MarketPhysicalEpoch
import Mathlib.Algebra.Order.Floor.Semiring

/-! Explicit fuel for the first cap and subsequent cap-halving dialogues. -/

namespace Cake.Cubic.Market.RecordedMarket
open Cake.NearCubic Cake.NearCubic.Physical
open scoped BigOperators

noncomputable section

variable {k : ℕ} [NeZero k]

def initialFuel (k : ℕ) : ℕ := 128 * k ^ 2 + 1

theorem initialFuel_enough (k : ℕ) [NeZero k] :
    16 * (2 + Real.log (k : ℝ)) / (budget (Fin k) / 4) < (initialFuel k : ℝ) := by
  have hk : (0 : ℝ) < k := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hk1 : (1 : ℝ) ≤ k := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hden : 0 < budget (Fin k) / 4 := by
    have h := budget_pos (I := Fin k)
    positivity
  have hnum : 16 * (2 + Real.log (k : ℝ)) ≤ 32 * (k : ℝ) := by
    linarith only [Real.log_le_sub_one_of_pos hk, hk1]
  have hcalc : (32 * (k : ℝ)) / (budget (Fin k) / 4) = 128 * (k : ℝ) ^ 2 := by
    unfold budget
    rw [Fintype.card_fin]
    field_simp [hk.ne']
    norm_num
  have h := div_le_div_of_nonneg_right hnum hden.le
  rw [hcalc] at h
  unfold initialFuel
  push_cast
  linarith only [h]

theorem initialFuel_query_bound (k : ℕ) [NeZero k] :
    initialFuel k * (k + 1) ≤ 258 * k ^ 3 := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hsq : 1 ≤ k ^ 2 := by
    have h := Nat.mul_le_mul hk hk
    simpa [pow_two] using h
  calc
    initialFuel k * (k + 1) ≤ (129 * k ^ 2) * (2 * k) := by
      apply Nat.mul_le_mul
      · unfold initialFuel
        have h : 129 * k ^ 2 = 128 * k ^ 2 + k ^ 2 := by ring
        rw [h]
        exact Nat.add_le_add_left hsq _
      · omega
    _ = 258 * k ^ 3 := by ring

/-- The initial cap `1/k` is reached by a concrete priced-chart dialogue
using an explicit cubic number of ordinary queries. -/
theorem initialPriceCap_checked (v : Fin k → Valuation) (s : RecordedMarket k (budget (Fin k) / 4))
    (ledger : s.sound v) :
    Dialogue.Checked v
      (fun t => t.Capped ∧ t.sound v ∧ ∀ (A : Type) [AddCommMonoid A]
        (w : Content A), t.content w = s.content w)
      (initialFuel k * (k + 1))
      (runEpoch (div_pos budget_pos (by norm_num)) (initialFuel k) s) := by
  have hb := budget_pos (I := Fin k)
  exact firstEpoch_checked (div_pos hb (by norm_num)) (by linarith only [hb])
    v _ s ledger (initialFuel_enough k)

theorem initialPriceCap_checked_full
    (v : Fin k → Valuation) (s : RecordedMarket k (budget (Fin k) / 4)) (ledger : s.sound v) :
    Dialogue.Checked v (CappedPost v s (initialFuel k)) (initialFuel k * (k + 1))
      (runEpoch (div_pos budget_pos (by norm_num)) (initialFuel k) s) := by
  have hb := budget_pos (I := Fin k)
  exact firstEpoch_checked_full (div_pos hb (by norm_num)) (by linarith only [hb])
    v _ s ledger (initialFuel_enough k)

theorem capEpochConstant_le_2048 : capEpochConstant ≤ 2048 := by
  unfold capEpochConstant
  rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]
  change 257 + 256 * (9 * Real.log 2) ≤ 2048
  linarith only [Real.log_two_lt_d9]

def halvingFuel (cap : ℝ) : ℕ := ⌈2048 / cap⌉₊ + 1

theorem halvingFuel_enough {cap : ℝ} (hcap : 0 < cap) :
    capEpochConstant / cap < (halvingFuel cap : ℝ) := by
  have h1 := div_le_div_of_nonneg_right capEpochConstant_le_2048 hcap.le
  have h2 := Nat.le_ceil (2048 / cap)
  unfold halvingFuel
  push_cast
  linarith only [h1, h2]

theorem halvingFuel_bound {cap : ℝ} (hcap : 0 < cap) :
    (halvingFuel cap : ℝ) ≤ 2048 / cap + 2 := by
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2048 / cap)
  unfold halvingFuel
  push_cast
  linarith only [h]

def changeTariff {b a : ℝ} (old : RecordedMarket k b) (ha : 0 < a) :
    RecordedMarket k a :=
  ofChart old.chart ha

/-- Switch the tariff and halve a fixed old cap with a genuine bounded
query dialogue. Every result is a sound re-cleared chart partition. -/
theorem halvingPriceCap_checked_full {b a cap : ℝ} (hb : 0 < b) (ha : 0 < a)
    (hbudget : a ≤ budget (Fin k)) (hv : 0 < cap) (hva : cap ≤ 8 * a)
    (v : Fin k → Valuation) (old : RecordedMarket k b) (ledger : old.sound v)
    (hcap : ∀ p, old.price p ≤ cap) :
    Dialogue.Checked v (CappedPost v old (halvingFuel cap))
      (halvingFuel cap * (k + 1))
      (runEpoch ha (halvingFuel cap) (old.changeTariff ha)) := by
  let start := old.changeTariff ha
  let fuel := halvingFuel cap
  have checked := runEpoch_checked ha hbudget v fuel start ledger
  apply checked_imp checked
  intro t h
  refine ⟨?_, h.sound, h.conserve, h.cellCount⟩
  rcases h.capped_or_exhausted with capped | gain
  · exact capped
  · have hs := h.fixedPrices old.clearing.scale cap (fun i => (old.clearing.scale_pos i).le)
      hv.le hcap
    have hmass := (old.clearing.total_price_bounds hb).2
    have htotal : (∑ p, t.chart.numeric.price old.clearing.scale p) ≤ 1 + (fuel : ℝ) * cap :=
      hs.2.trans (add_le_add_left hmass _)
    have hcount := start.chart.numeric.halving_epoch_bound t.chart.numeric ha hb hv hva
      old.clearing start.clearing t.clearing fuel hs.1 htotal gain
    exact False.elim (not_lt_of_ge hcount (halvingFuel_enough hv))

theorem halvingPriceCap_checked {b a cap : ℝ} (hb : 0 < b) (ha : 0 < a)
    (hbudget : a ≤ budget (Fin k)) (hv : 0 < cap) (hva : cap ≤ 8 * a)
    (v : Fin k → Valuation) (old : RecordedMarket k b) (ledger : old.sound v)
    (hcap : ∀ p, old.price p ≤ cap) :
    Dialogue.Checked v
      (fun t => t.Capped ∧ t.sound v ∧ ∀ (A : Type) [AddCommMonoid A]
        (w : Content A), t.content w = old.content w)
      (halvingFuel cap * (k + 1))
      (runEpoch ha (halvingFuel cap) (old.changeTariff ha)) :=
  checked_imp (halvingPriceCap_checked_full hb ha hbudget hv hva v old ledger hcap)
    (fun _ h => ⟨h.capped, h.sound, h.conserve⟩)

end
end Cake.Cubic.Market.RecordedMarket
