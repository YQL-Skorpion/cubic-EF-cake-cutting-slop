import Cake.Cubic.MarketPhysicalCaps
import Cake.Cubic.MarketPrivate

/-! The complete deterministic small-price preparation as an ordinary
Robertson–Webb dialogue. Its numerical market decisions use finite
arithmetic and each physical refinement charges its interval queries. -/

namespace Cake.Cubic.Market.RecordedMarket
open Cake.NearCubic Cake.NearCubic.Physical
open scoped BigOperators

noncomputable section

variable {k : ℕ} [NeZero k]

def dyadicCap (w : ℝ) (m : ℕ) : ℝ := (2 : ℝ) ^ m * w

theorem dyadicCap_pos {w : ℝ} (hw : 0 < w) (m : ℕ) : 0 < dyadicCap w m := by
  unfold dyadicCap
  positivity

theorem dyadicCap_succ (w : ℝ) (m : ℕ) : dyadicCap w (m + 1) = 2 * dyadicCap w m := by
  unfold dyadicCap
  rw [pow_succ]
  ring

theorem dyadicCap_monotone {w : ℝ} (hw : 0 ≤ w) : Monotone (dyadicCap w) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij) hw

def dyadicCandidates (b w : ℝ) : Finset ℕ :=
  (Finset.range (⌈b / w⌉₊ + 1)).filter fun m => dyadicCap w m ≤ b

theorem dyadicCandidates_nonempty {b w : ℝ} (h : w ≤ b) :
    (dyadicCandidates b w).Nonempty := by
  refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
  simpa [dyadicCap] using h

def dyadicIndex (b w : ℝ) (h : w ≤ b) : ℕ :=
  (dyadicCandidates b w).max' (dyadicCandidates_nonempty h)

theorem dyadicIndex_lower {b w : ℝ} (h : w ≤ b) :
    dyadicCap w (dyadicIndex b w h) ≤ b :=
  (Finset.mem_filter.mp (Finset.max'_mem (dyadicCandidates b w) (dyadicCandidates_nonempty h))).2

theorem dyadicIndex_upper {b w : ℝ} (hw : 0 < w) (h : w ≤ b) :
    b ≤ 2 * dyadicCap w (dyadicIndex b w h) := by
  obtain ⟨j, h₁, h₂⟩ := exists_nat_pow_near ((le_div_iff₀ hw).mpr (by simpa using h))
    (by norm_num : (1 : ℝ) < 2)
  have hj : (j : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
  have hnat : j ≤ ⌈b / w⌉₊ := by exact_mod_cast (hj.trans h₁).trans (Nat.le_ceil (b / w))
  have hm : j ∈ dyadicCandidates b w := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), (le_div_iff₀ hw).mp h₁⟩
  have hmax : j ≤ dyadicIndex b w h := Finset.le_max' _ _ hm
  have hpow := dyadicCap_monotone hw.le (Nat.succ_le_succ hmax)
  rw [← dyadicCap_succ]
  exact ((div_lt_iff₀ hw).mp h₂).le.trans hpow

def dyadicFuel (w : ℝ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => halvingFuel (dyadicCap w (m + 1)) + dyadicFuel w m

theorem halvingFuel_bound_unit {cap : ℝ} (hc : 0 < cap) (h1 : cap ≤ 1) :
    (halvingFuel cap : ℝ) ≤ 2050 / cap := by
  refine (halvingFuel_bound hc).trans ?_
  have h : (2 : ℝ) ≤ 2 / cap :=
    (le_div_iff₀ hc).mpr (by linarith only [h1])
  rw [show (2050 : ℝ) = 2048 + 2 by norm_num, add_div]
  exact add_le_add_right h _

theorem dyadicFuel_bound {w : ℝ} (hw : 0 < w) (m : ℕ) (hcap : dyadicCap w m ≤ 1) :
    (dyadicFuel w m : ℝ) ≤ 2050 / w - 2050 / dyadicCap w m := by
  induction m with
  | zero => simp [dyadicFuel, dyadicCap]
  | succ m ih =>
    have hv₁ := dyadicCap_pos hw m
    have hv₀ := dyadicCap_pos hw (m + 1)
    have hsmall : dyadicCap w m ≤ 1 :=
      (dyadicCap_monotone hw.le (Nat.le_succ m)).trans hcap
    have hsplit : 2050 / dyadicCap w (m + 1) + (2050 / w - 2050 / dyadicCap w m) =
        2050 / w - 2050 / dyadicCap w (m + 1) := by
      rw [dyadicCap_succ]
      field_simp [hw.ne', hv₁.ne']
      ring
    rw [dyadicFuel, Nat.cast_add, ← hsplit]
    exact add_le_add (halvingFuel_bound_unit hv₀ hcap) (ih hsmall)

private def changeParameter {a b : ℝ} (h : a = b) (s : RecordedMarket k a) : RecordedMarket k b :=
  h ▸ s

private theorem changeParameter_post {a b : ℝ} (h : a = b)
    {s : RecordedMarket k a} {v : Fin k → Valuation} (hs : s.sound v) (hc : s.Capped) :
    CappedPost v s 0 (changeParameter h s) := by
  subst b
  exact ⟨hc, hs, fun _ _ _ => rfl, by simp only [changeParameter, Nat.add_zero]; exact le_rfl⟩

private theorem changeParameter_basic {a b : ℝ} (h : a = b) {s : RecordedMarket k a}
    (hb : s.Basic) : (changeParameter h s).Basic := by
  subst b
  exact hb

def dyadicDialogue (w : ℝ) (hw : 0 < w) : (m : ℕ) →
    RecordedMarket k (dyadicCap w m / 4) → Dialogue (Fin k) (RecordedMarket k (w / 4))
  | 0, s => .ret (changeParameter (by simp [dyadicCap]) s)
  | m + 1, s =>
    let ha : 0 < dyadicCap w m / 4 := div_pos (dyadicCap_pos hw m) (by norm_num)
    (runEpoch ha (halvingFuel (dyadicCap w (m + 1))) (s.changeTariff ha)).bind
      (dyadicDialogue w hw m)

theorem CappedPost.append {a b c : ℝ} {v : Fin k → Valuation} {n m : ℕ}
    {s : RecordedMarket k a} {t : RecordedMarket k b} {u : RecordedMarket k c}
    (h₁ : CappedPost v s n t) (h₂ : CappedPost v t m u) : CappedPost v s (n + m) u := by
  refine ⟨h₂.capped, h₂.sound, fun A _ w => (h₂.conserve A w).trans (h₁.conserve A w), ?_⟩
  have h := h₁.cellCount
  have h' := h₂.cellCount
  omega

theorem dyadicDialogue_checked_withBasic (w : ℝ) (hw : 0 < w) (v : Fin k → Valuation) (m : ℕ)
    (s : RecordedMarket k (dyadicCap w m / 4)) (hbudget : dyadicCap w m ≤ budget (Fin k))
    (ledger : s.sound v) (hcap : s.Capped) :
    Dialogue.Checked v (fun t => CappedPost v s (dyadicFuel w m) t ∧ (s.Basic → t.Basic))
      (dyadicFuel w m * (k + 1))
      (dyadicDialogue w hw m s) := by
  induction m with
  | zero =>
    exact .ret ⟨changeParameter_post (by simp [dyadicCap]) ledger hcap,
      changeParameter_basic (by simp [dyadicCap])⟩
  | succ m ih =>
    have hparam : 0 < dyadicCap w m / 4 := div_pos (dyadicCap_pos hw m) (by norm_num)
    have hv₀ := dyadicCap_pos hw (m + 1)
    have hv₁ := dyadicCap_pos hw m
    have hh : dyadicCap w (m + 1) = 2 * dyadicCap w m := dyadicCap_succ w m
    have hsmall := (dyadicCap_monotone hw.le (Nat.le_succ m)).trans hbudget
    have hc₀ (p : s.Cell) : s.price p ≤ dyadicCap w (m + 1) := by
      have h := hcap p
      change _ ≤ 4 * (dyadicCap w (m + 1) / 4) at h
      linarith only [h]
    have check := halvingPriceCap_checked_full (div_pos hv₀ (by norm_num)) hparam
      (by linarith only [hsmall, hv₁]) hv₀ (by linarith only [hh])
      v s ledger hc₀
    have checkBasic := runEpoch_basic_checked hparam v (halvingFuel (dyadicCap w (m + 1)))
      (s.changeTariff hparam) ledger (ofChart_basic _ hparam)
    rw [dyadicDialogue, dyadicFuel, Nat.add_mul]
    apply (checked_and check checkBasic).bind
    rintro t ⟨ht, tBasic⟩
    exact checked_imp (ih t hsmall ht.sound ht.capped) (fun _ h => ⟨ht.append h.1, fun _ => h.2 tBasic⟩)

theorem dyadicDialogue_checked (w : ℝ) (hw : 0 < w) (v : Fin k → Valuation) (m : ℕ)
    (s : RecordedMarket k (dyadicCap w m / 4)) (hbudget : dyadicCap w m ≤ budget (Fin k))
    (ledger : s.sound v) (hcap : s.Capped) :
    Dialogue.Checked v (CappedPost v s (dyadicFuel w m)) (dyadicFuel w m * (k + 1))
      (dyadicDialogue w hw m s) :=
  checked_imp (dyadicDialogue_checked_withBasic w hw v m s hbudget ledger hcap) (fun _ h => h.1)

theorem budget_le_one_fin : budget (Fin k) ≤ 1 := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  unfold budget
  rw [Fintype.card_fin]
  simpa only [one_div, inv_one] using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hk)

theorem smallTarget_le_budget {w : ℝ} (h : w ≤ 1 / (8 * (k : ℝ) ^ 2)) :
    w ≤ budget (Fin k) := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  refine h.trans ?_
  unfold budget
  rw [Fintype.card_fin]
  rw [← one_div]
  apply one_div_le_one_div_of_le (by linarith : 0 < (k : ℝ))
  nlinarith only [hk, mul_nonneg (by linarith : 0 ≤ (k : ℝ) - 1) (by linarith : 0 ≤ (k : ℝ))]

def preparationFuel (k : ℕ) [NeZero k] (w : ℝ) (h : w ≤ budget (Fin k)) : ℕ :=
  initialFuel k + (halvingFuel (budget (Fin k)) + dyadicFuel w (dyadicIndex (budget (Fin k)) w h))

/-- Run the initial cap, the transition to the largest dyadic cap below
it, and then the exact dyadic halving sequence down to the requested cap. -/
def prepareDialogue (w : ℝ) (hw : 0 < w) (h : w ≤ budget (Fin k))
    (s : RecordedMarket k (budget (Fin k) / 4)) : Dialogue (Fin k) (RecordedMarket k (w / 4)) :=
  let m := dyadicIndex (budget (Fin k)) w h
  let ha : 0 < dyadicCap w m / 4 := div_pos (dyadicCap_pos hw m) (by norm_num)
  (runEpoch (div_pos budget_pos (by norm_num)) (initialFuel k) s).bind fun start =>
    (runEpoch ha (halvingFuel (budget (Fin k))) (start.changeTariff ha)).bind
      (dyadicDialogue w hw m)

theorem prepareDialogue_checked_basic (w : ℝ) (hw : 0 < w) (h : w ≤ budget (Fin k))
    (v : Fin k → Valuation) (s : RecordedMarket k (budget (Fin k) / 4)) (ledger : s.sound v) :
    Dialogue.Checked v (fun t => CappedPost v s (preparationFuel k w h) t ∧ t.Basic)
      (preparationFuel k w h * (k + 1)) (prepareDialogue w hw h s) := by
  let b := budget (Fin k)
  let m := dyadicIndex b w h
  have hb : 0 < b := budget_pos
  have ha : 0 < dyadicCap w m / 4 := div_pos (dyadicCap_pos hw m) (by norm_num)
  have hv := dyadicCap_pos hw m
  have hbottom : dyadicCap w m ≤ b := dyadicIndex_lower h
  have htop : b ≤ 2 * dyadicCap w m := dyadicIndex_upper hw h
  have initial := initialPriceCap_checked_full v s ledger
  unfold preparationFuel prepareDialogue
  simp only [Nat.add_mul]
  apply initial.bind
  intro start hs
  have hcap (p : start.Cell) : start.price p ≤ b := by
    have h := hs.capped p
    change _ ≤ 4 * (b / 4) at h
    linarith only [h]
  have adjust := halvingPriceCap_checked_full (div_pos hb (by norm_num)) ha
    (by linarith only [hbottom, hv]) hb (by linarith only [htop])
    v start hs.sound hcap
  have adjustBasic := runEpoch_basic_checked ha v (halvingFuel b) (start.changeTariff ha)
    hs.sound (ofChart_basic _ ha)
  apply (checked_and adjust adjustBasic).bind
  rintro t ⟨ht, tBasic⟩
  have series := dyadicDialogue_checked_withBasic w hw v m t hbottom ht.sound ht.capped
  exact checked_imp series (fun _ hs' => ⟨hs.append (ht.append hs'.1), hs'.2 tBasic⟩)

theorem prepareDialogue_checked (w : ℝ) (hw : 0 < w) (h : w ≤ budget (Fin k))
    (v : Fin k → Valuation) (s : RecordedMarket k (budget (Fin k) / 4)) (ledger : s.sound v) :
    Dialogue.Checked v (CappedPost v s (preparationFuel k w h))
      (preparationFuel k w h * (k + 1)) (prepareDialogue w hw h s) :=
  checked_imp (prepareDialogue_checked_basic w hw h v s ledger) (fun _ h => h.1)

theorem preparationFuel_bound {w : ℝ} (hw : 0 < w)
    (hsmall : w ≤ 1 / (8 * (k : ℝ) ^ 2)) :
    (preparationFuel k w (smallTarget_le_budget hsmall) : ℝ) ≤ 4117 / w := by
  let b := budget (Fin k)
  let m := dyadicIndex b w (smallTarget_le_budget hsmall)
  have hb : 0 < b := budget_pos
  have hwb : w ≤ b := smallTarget_le_budget hsmall
  have hb1 : b ≤ 1 := budget_le_one_fin
  have hw1 : w ≤ 1 := hwb.trans hb1
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hinit : (initialFuel k : ℝ) ≤ 17 / w := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * (k : ℝ) ^ 2)).mp hsmall
    apply (le_div_iff₀ hw).mpr
    unfold initialFuel
    push_cast
    nlinarith only [h, hw1]
  have hadjust := (halvingFuel_bound_unit hb hb1).trans
    (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2050) hw hwb)
  have hv := dyadicCap_pos hw m
  have hv1 : dyadicCap w m ≤ 1 := (dyadicIndex_lower hwb).trans hb1
  have hseries := (dyadicFuel_bound hw m hv1).trans
    (sub_le_self _ (div_nonneg (by norm_num) hv.le))
  unfold preparationFuel
  push_cast
  change (initialFuel k : ℝ) + ((halvingFuel b : ℝ) + dyadicFuel w m) ≤ _
  calc
    _ ≤ 17 / w + (2050 / w + 2050 / w) := add_le_add hinit (add_le_add hadjust hseries)
    _ = _ := by ring

/-- A cubic query bound at the paper's cap `u = c₀/k²`; the stronger
`O(k/u)` estimate is explicit at every admissible target. -/
theorem preparationQuery_bound {w : ℝ} (hw : 0 < w)
    (hsmall : w ≤ 1 / (8 * (k : ℝ) ^ 2)) :
    ((preparationFuel k w (smallTarget_le_budget hsmall) * (k + 1) : ℕ) : ℝ) ≤
      8234 * (k : ℝ) / w := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hscale : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith only [hk]
  push_cast
  calc
    _ ≤ (4117 / w) * (2 * (k : ℝ)) :=
      mul_le_mul (preparationFuel_bound hw hsmall) hscale (by positivity) (by positivity)
    _ = _ := by ring

theorem preparationQuery_cubic {c : ℝ} (hc : 0 < c) (hsmall : c ≤ 1 / 8)
    (h : c / (k : ℝ) ^ 2 ≤ budget (Fin k)) :
    ((preparationFuel k (c / (k : ℝ) ^ 2) h * (k + 1) : ℕ) : ℝ) ≤
      (8234 / c) * (k : ℝ) ^ 3 := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have htarget : c / (k : ℝ) ^ 2 ≤ 1 / (8 * (k : ℝ) ^ 2) := by
    have hs := div_le_div_of_nonneg_right hsmall (sq_nonneg (k : ℝ))
    exact hs.trans_eq (by ring)
  calc
    _ ≤ 8234 * (k : ℝ) / (c / (k : ℝ) ^ 2) :=
      preparationQuery_bound (div_pos hc (sq_pos_of_pos hk)) htarget
    _ = _ := by field_simp [hk.ne', hc.ne']

theorem preparedMarket_properties {a w : ℝ} (hw : 0 < w)
    {s : RecordedMarket k a} {t : RecordedMarket k (w / 4)}
    {v : Fin k → Valuation} {fuel : ℕ} (result : CappedPost v s fuel t) (basic : t.Basic) :
    (∀ p, t.price p ≤ w) ∧
    (∀ i, budget (Fin k) / 2 ≤ t.clearing.scale i ∧ t.clearing.scale i ≤ 1) ∧
    (∀ i, budget (Fin k) / 2 ≤ t.clearing.spend i ∧ t.clearing.spend i ≤ budget (Fin k)) ∧
    ∀ i, budget (Fin k) / 2 - ((k - 1 : ℕ) : ℝ) * w ≤ privatePrice t.price t.clearing.fraction i := by
  have ha : 0 < w / 4 := div_pos hw (by norm_num)
  have hcap (p : t.Cell) : t.price p ≤ w := by
    have h := result.capped p
    change _ ≤ 4 * (w / 4) at h
    linarith only [h]
  refine ⟨hcap, t.clearing.scale_bounds ha, t.clearing.spend_bounds ha, fun i => ?_⟩
  have hs : positiveShared (fun p => charge (w / 4) (t.price p)) t.clearing.fraction ≤
      Fintype.card (Fin k) - 1 := by
    unfold Basic at basic
    simpa only [Fintype.card_fin] using basic
  have hp := t.clearing.private_price_lower_bound t.chart.numeric ha hw.le hcap hs i
  simpa only [Fintype.card_fin, price] using hp

end
end Cake.Cubic.Market.RecordedMarket
