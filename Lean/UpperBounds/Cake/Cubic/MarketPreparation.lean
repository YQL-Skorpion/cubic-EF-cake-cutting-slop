import Cake.Cubic.MarketRun

/-! Chain the initial and dyadic price-cap epochs. Changing the tariff
parameter preserves the table and uses no splits. -/

namespace Cake.Cubic.Market
open scoped BigOperators

noncomputable section
universe u v

variable {I : Type u} [Fintype I] [Nonempty I]

def capEpochConstant : ℝ := 257 + 256 * Real.log 512

theorem capEpochConstant_nonneg : 0 ≤ capEpochConstant := by
  unfold capEpochConstant
  linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 512)]

inductive RefinementPath :
    {a : ℝ} → State.{u, v} I a → {b : ℝ} → State.{u, v} I b → ℕ → Prop where
  | run {a} {s t : State.{u, v} I a} {n} : SplitRun s t n → RefinementPath s t n
  | changeTariff {a} (s : State.{u, v} I a) (b : ℝ) (hb : 0 < b) :
    RefinementPath s (s.chooseClearing b hb) 0
  | append {a b c} {s : State.{u, v} I a} {t : State.{u, v} I b} {w : State.{u, v} I c}
      {n m} : RefinementPath s t n → RefinementPath t w m → RefinementPath s w (n + m)

theorem RefinementPath.cast {a b : ℝ} (h : a = b) (s : State.{u, v} I a) :
    RefinementPath s (h ▸ s) 0 := by
  subst b
  exact RefinementPath.run (SplitRun.nil s)

theorem State.Capped.cast {a b : ℝ} (h : a = b) {s : State.{u, v} I a}
    (hc : s.Capped) : (h ▸ s : State.{u, v} I b).Capped := by
  subst b
  exact hc

variable (halves : ∀ a, HalvingProvider.{u, v} I a)
include halves

theorem halving_epoch {a v₀ w : ℝ} (s : State.{u, v} I a) (ha : 0 < a)
    (hv : 0 < v₀) (hw : 0 < w) (hv₂ : v₀ ≤ 2 * w) (hwBudget : w / 4 ≤ budget I)
    (hc : ∀ p, s.table.price s.clearing.scale p ≤ v₀) :
    ∃ (n : ℕ) (t : State.{u, v} I (w / 4)), RefinementPath s t n ∧ t.Capped ∧
      (n : ℝ) ≤ capEpochConstant / v₀ := by
  have hparam : 0 < w / 4 := by positivity
  let init := s.chooseClearing (w / 4) hparam
  have hbound n t (run : SplitRun init t n) : (n : ℝ) ≤ capEpochConstant / v₀ :=
    run.halving_epoch_count hparam hwBudget ha hv (by linarith only [hv₂]) s.clearing hc
  obtain ⟨n, t, ht, hcap, hn⟩ := exists_capped_of_run_bound hparam init (halves _)
    (capEpochConstant / v₀) hbound
  have hfirst : RefinementPath s init 0 := RefinementPath.changeTariff s _ hparam
  exact ⟨n, t, by simpa using hfirst.append (RefinementPath.run ht), hcap, hn⟩

theorem dyadic_epochs {w : ℝ} (hw : 0 < w) :
    ∀ (m : ℕ) (s : State.{u, v} I (((2 : ℝ) ^ m * w) / 4)),
    (2 : ℝ) ^ m * w ≤ budget I → s.Capped →
    ∃ (n : ℕ) (t : State.{u, v} I (w / 4)), RefinementPath s t n ∧ t.Capped ∧
      (n : ℝ) ≤ capEpochConstant / w - capEpochConstant / ((2 : ℝ) ^ m * w) := by
  intro m
  induction m with
  | zero =>
    intro s _ hcap
    have hparam : (2 : ℝ) ^ 0 * w / 4 = w / 4 := by simp
    exact ⟨0, hparam ▸ s, RefinementPath.cast hparam s, hcap.cast hparam, by simp⟩
  | succ m ih =>
    intro s hbudget hc
    let v₀ := (2 : ℝ) ^ (m + 1) * w
    let v₁ := (2 : ℝ) ^ m * w
    have hv₁ : 0 < v₁ := by positivity
    have hv₀ : 0 < v₀ := by positivity
    have hhalf : v₀ = 2 * v₁ := by
      dsimp [v₀, v₁]
      rw [pow_succ]
      ring
    have hbudget₁ : v₁ ≤ budget I := by
      change v₀ ≤ budget I at hbudget
      linarith only [hhalf, hv₁, hbudget]
    have hc₀ : ∀ p, s.table.price s.clearing.scale p ≤ v₀ := by
      intro p
      have h := hc p
      change _ ≤ 4 * (v₀ / 4) at h
      linarith only [h]
    obtain ⟨n, t, hpath, ht, hn⟩ :=
      halving_epoch halves s (by positivity : 0 < v₀ / 4) hv₀ hv₁ hhalf.le
        (by linarith only [hbudget₁, hv₁]) hc₀
    obtain ⟨r, z, hr, hz, hcount⟩ := ih t hbudget₁ ht
    refine ⟨n + r, z, hpath.append hr, hz, ?_⟩
    have hcalc : capEpochConstant / v₀ + (capEpochConstant / w - capEpochConstant / v₁) =
        capEpochConstant / w - capEpochConstant / v₀ := by
      rw [hhalf]
      field_simp [hw.ne', hv₁.ne']
      ring
    change (r : ℝ) ≤ capEpochConstant / w - capEpochConstant / v₁ at hcount
    change ((n + r : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, ← hcalc]
    exact add_le_add hn hcount

/-- The complete geometric split-count estimate for a normalized table.
Each step in the resulting path is a legal observed split or a cost-free
change of tariff. -/
theorem exists_refinement_to_cap {w : ℝ} (hw : 0 < w)
    (hsmall : w ≤ 1 / (8 * (Fintype.card I : ℝ) ^ 2))
    (s : State.{u, v} I (budget I / 4)) :
    ∃ (n : ℕ) (t : State.{u, v} I (w / 4)), RefinementPath s t n ∧ t.Capped ∧
      (n : ℝ) ≤ (16 + 2 * capEpochConstant) / w := by
  let k : ℝ := Fintype.card I
  have hk : 1 ≤ k := by
    exact Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr inferInstance)
  let b := budget I
  have hb : 0 < b := budget_pos
  have hbFormula : b = k⁻¹ := rfl
  have hwBudget : w ≤ b := by
    refine hsmall.trans ?_
    change 1 / (8 * k ^ 2) ≤ b
    rw [hbFormula, ← one_div]
    apply one_div_le_one_div_of_le (by linarith : 0 < k)
    nlinarith only [hk, mul_nonneg (by linarith : 0 ≤ k - 1) (by linarith : 0 ≤ k)]
  have hfirstParam : 0 < b / 4 := by positivity
  have hfirstBudget : b / 4 ≤ budget I := by change b / 4 ≤ b; linarith only [hb]
  obtain ⟨n, t, hrun, ht, hcount⟩ := exists_capped_of_run_bound hfirstParam s (halves _)
    (16 * (2 + Real.log k) / (b / 4))
    (fun _ _ run => run.first_epoch_count hfirstParam hfirstBudget)
  have hfirst : (n : ℝ) ≤ 16 / w := by
    have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < k)
    have hlog' : 16 * (2 + Real.log k) ≤ 32 * k := by linarith only [hk, hlog]
    have hcalc : (32 * k) / (b / 4) = 128 * k ^ 2 := by
      rw [hbFormula]
      field_simp [show k ≠ 0 by linarith]
      norm_num
    apply hcount.trans
    refine (div_le_div_of_nonneg_right hlog' hfirstParam.le).trans ?_
    rw [hcalc]
    apply (le_div_iff₀ hw).mpr
    have hx := (le_div_iff₀ (by positivity : 0 < 8 * k ^ 2)).mp hsmall
    nlinarith only [hx]
  obtain ⟨m, hm, hmtop⟩ := exists_nat_pow_near
    ((le_div_iff₀ hw).mpr (by simpa using hwBudget)) (by norm_num : (1 : ℝ) < 2)
  let v₀ := (2 : ℝ) ^ m * w
  have hv₀ : 0 < v₀ := by positivity
  have hvBudget : v₀ ≤ b := (le_div_iff₀ hw).mp hm
  have hvLower : b ≤ 2 * v₀ := by
    have h := (div_lt_iff₀ hw).mp hmtop
    rw [pow_succ] at h
    change _ ≤ 2 * ((2 : ℝ) ^ m * w)
    linarith only [h, mul_assoc ((2 : ℝ) ^ m) 2 w,
      mul_comm ((2 : ℝ) ^ m) 2, mul_assoc 2 ((2 : ℝ) ^ m) w]
  have htCap : ∀ p, t.table.price t.clearing.scale p ≤ b := by
    intro p
    have h := ht p
    change _ ≤ 4 * (b / 4) at h
    linarith only [h]
  obtain ⟨r, z, hzPath, hz, hzCount⟩ := halving_epoch halves t hfirstParam hb hv₀ hvLower
    (by linarith only [hvBudget, hv₀]) htCap
  obtain ⟨q, final, hfinalPath, hfinal, hfinalCount⟩ :=
    dyadic_epochs halves hw m z hvBudget hz
  refine ⟨(n + r) + q, final, ((RefinementPath.run hrun).append hzPath).append hfinalPath,
    hfinal, ?_⟩
  have hr : (r : ℝ) ≤ capEpochConstant / w :=
    hzCount.trans (div_le_div_of_nonneg_left capEpochConstant_nonneg hw hwBudget)
  have hq : (q : ℝ) ≤ capEpochConstant / w := hfinalCount.trans
    (sub_le_self _ (div_nonneg capEpochConstant_nonneg hv₀.le))
  push_cast
  rw [add_div, mul_div_assoc]
  linarith only [hfirst, hr, hq]

end
end Cake.Cubic.Market
