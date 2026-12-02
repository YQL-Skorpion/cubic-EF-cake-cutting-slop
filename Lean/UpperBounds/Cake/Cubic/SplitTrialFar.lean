import Cake.Cubic.SplitTrialFarPreparation
import Cake.Cubic.SplitTrialMenu

/-! From a failed histogram, a single bounded deterministic dialogue
prepares the small-price market and produces the initial forcing split. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market Market.RecordedMarket
open scoped BigOperators Classical
noncomputable section

variable {k : ℕ} [NeZero k] {P : Type} [Fintype P]

def farCap (k : ℕ) (c : ℝ) : ℝ := c / (k : ℝ) ^ 2

def farCellConstant (c : ℝ) : ℝ := 2 + 4117 / c

def farScanConstant (β c : ℝ) : ℝ := 2 * (c / (β / (16 * farCellConstant c))) + 2

theorem farCap_pos {c : ℝ} (hc : 0 < c) : 0 < farCap k c := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  exact div_pos hc (by positivity)

omit [NeZero k] in
theorem farCap_small {c : ℝ} (hsmall : c ≤ 1 / 8) :
    farCap k c ≤ 1 / (8 * (k : ℝ) ^ 2) :=
  (div_le_div_of_nonneg_right hsmall (sq_nonneg _)).trans_eq (by ring)

theorem farCap_budget {c : ℝ} (hsmall : c ≤ 1 / 8) : farCap k c ≤ budget (Fin k) :=
  smallTarget_le_budget (farCap_small hsmall)

theorem far_market_parameters {v : Fin k → Valuation} {H : ChartTable k P}
    {row ref : Fin k} {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) (hsmall : c ≤ 1 / 8)
    (hfail : β / (k : ℝ) ≤ histogramDiscrepancy H row ref)
    {s : RecordedMarket k (farCap k c / 4)}
    (post : FarMarketPost v H row ref (farCap k c)
      (preparationFuel k (farCap k c) (farCap_budget hsmall)) s) :
    let η := s.disagreementHeight row ref
    0 < η ∧
      1 ≤ (32 * farCellConstant c / β) * (k : ℝ) ^ 6 * (η / (8 * (k : ℝ) ^ 2)) ∧
      β / (16 * farCellConstant c) / (k : ℝ) ^ 5 ≤ η / (4 * (k : ℝ)) := by
  let C := farCellConstant c
  let η := s.disagreementHeight row ref
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hC : 0 < C := by unfold C farCellConstant; positivity
  have size : (Fintype.card s.Cell : ℝ) ≤ C * (k : ℝ) ^ 2 := by
    have funds := preparationFuel_bound (farCap_pos (k := k) hc) (farCap_small hsmall)
    have cards : (Fintype.card s.Cell : ℝ) ≤ 2 +
        (preparationFuel k (farCap k c) (farCap_budget hsmall) : ℝ) := by
      exact_mod_cast post.size
    calc
      _ ≤ 2 + 4117 / farCap k c := cards.trans (add_le_add_right funds _)
      _ = 2 + (4117 / c) * (k : ℝ) ^ 2 := by rw [farCap, div_div_eq_mul_div, mul_div_right_comm]
      _ ≤ C * (k : ℝ) ^ 2 := by
        unfold C farCellConstant
        rw [add_mul]
        have hks := one_le_pow₀ hk₁ (n := 2)
        linarith only [hks]
  have scales := (s.clearing.scale_bounds (div_pos (farCap_pos hc) (by norm_num)) row).1
  have scale : 1 / (2 * (k : ℝ)) ≤ s.clearing.scale row := by
    unfold budget at scales
    rw [Fintype.card_fin] at scales
    rw [show (1 : ℝ) / (2 * (k : ℝ)) = (k : ℝ)⁻¹ / 2 by field_simp]
    exact scales
  have hbound := forcing_residue_bound hk hβ hC (abs_nonneg _) hfail scale size post.discrepancy
    (bank := 1) le_rfl
  dsimp only at hbound ⊢
  have simplified : (32 * C / β) * (k : ℝ) ^ 6 * (η / (8 * (k : ℝ) ^ 2)) =
      (4 * C * (k : ℝ) ^ 4 * η) / β := by field_simp; ring
  have hη : 0 < η := by
    have pos := (lt_div_iff₀ (by positivity : 0 < 8 * (k : ℝ) ^ 2)).mp hbound.1
    rwa [zero_mul] at pos
  refine ⟨hη, hbound.2, ?_⟩
  have hleft : 1 ≤ (4 * C * (k : ℝ) ^ 4 * η) / β := by
    rw [← simplified]
    exact hbound.2
  have hn : β ≤ 4 * C * (k : ℝ) ^ 4 * η := by
    simpa using (le_div_iff₀ hβ).mp hleft
  calc
    _ = (β / (4 * C * (k : ℝ) ^ 4)) / (4 * (k : ℝ)) := by
      change β / (16 * C) / (k : ℝ) ^ 5 = _
      field_simp
      ring
    _ ≤ η / (4 * (k : ℝ)) :=
      div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hn))
        (by positivity)

theorem farMarket_scan_bound {v : Fin k → Valuation} {H : ChartTable k P}
    {row ref : Fin k} {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) (hsmall : c ≤ 1 / 8)
    (hfail : β / (k : ℝ) ≤ histogramDiscrepancy H row ref)
    {s : RecordedMarket k (farCap k c / 4)}
    (post : FarMarketPost v H row ref (farCap k c)
      (preparationFuel k (farCap k c) (farCap_budget hsmall)) s) :
    (forcingQueryCharge s.rawScale (s.disagreementOwner row ref) (s.disagreementCenter row ref)
      (s.chart.cells (s.disagreementCell row ref)) : ℝ) ≤ farScanConstant β c * (k : ℝ) ^ 3 := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hC : 0 < farCellConstant c := by unfold farCellConstant; positivity
  have h := far_market_parameters hβ hc hsmall hfail post
  rw [s.forcingQueryCharge_scaled]
  exact forcing_scan_query_cost hk (mul_nonneg (s.rawScale_positive _).le (s.chart.cell_nonneg _ _))
    (div_pos h.1 (by positivity)) (div_pos hβ (by positivity))
    (post.scaled_cap _ _) h.2.2 (by omega)

private theorem checked_raise {I X : Type*} {v : I → Valuation} {post : X → Prop}
    {d : Dialogue I X} {old new : ℕ} (check : Dialogue.Checked v post old d) (hle : old ≤ new) :
    Dialogue.Checked v post new d := by
  induction check generalizing new with
  | ret h => exact .ret h
  | ask _ ih =>
    cases new with
    | zero => omega
    | succ n => exact .ask (fun r legal => ih r legal (by omega))

structure FarSplitOutput (k : ℕ) [NeZero k] (u : ℝ) where
  market : RecordedMarket k (u / 4)
  pieces : List (List (Cell k))
  award : Option (ForcingAward k)

def farSplitDialogue (H : ChartTable k P) (row ref : Fin k) (c : ℝ)
    (hc : 0 < c) (hsmall : c ≤ 1 / 8) (v : Fin k → Valuation)
    (ledger : ∀ p, Sound v (H.cells p)) : Dialogue (Fin k) (FarSplitOutput k (farCap k c)) :=
  (prepareDialogue _ (farCap_pos hc) (farCap_budget hsmall)
    (initialDisagreementMarket H row ref v ledger)).bind fun s =>
    (forcingMenuDialogue s.rawScale (s.disagreementOwner row ref) (s.disagreementCenter row ref)
      (s.chart.cells (s.disagreementCell row ref)) (farCap k c)).bind fun out =>
        .ret ⟨s, out.1, out.2⟩

def farSplitCharge (k : ℕ) [NeZero k] (β c : ℝ) (hsmall : c ≤ 1 / 8) : ℕ :=
  preparationFuel k (farCap k c) (farCap_budget hsmall) * (k + 1) +
    ⌈farScanConstant β c * (k : ℝ) ^ 3⌉₊

theorem farSplitCharge_cubic {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) (hsmall : c ≤ 1 / 8) :
    (farSplitCharge k β c hsmall : ℝ) ≤
      (8234 / c + farScanConstant β c + 1) * (k : ℝ) ^ 3 := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hCube := one_le_pow₀ hk (n := 3)
  have prepared := preparationQuery_cubic hc hsmall (farCap_budget (k := k) hsmall)
  change ((preparationFuel k (farCap k c) (farCap_budget hsmall) * (k + 1) : ℕ) : ℝ) ≤
    (8234 / c) * (k : ℝ) ^ 3 at prepared
  have scanned := Nat.ceil_lt_add_one (show 0 ≤ farScanConstant β c * (k : ℝ) ^ 3 by
    unfold farScanConstant farCellConstant
    positivity)
  unfold farSplitCharge
  rw [Nat.cast_add]
  change _ + _ ≤ _
  nlinarith only [prepared, scanned, hCube]

structure FarSplitPost (v : Fin k → Valuation) (H : ChartTable k P) (row ref : Fin k)
    (β c : ℝ) (hsmall : c ≤ 1 / 8) (out : FarSplitOutput k (farCap k c)) : Prop where
  prepared : FarMarketPost v H row ref (farCap k c)
    (preparationFuel k (farCap k c) (farCap_budget hsmall)) out.market
  award : ∃ A, out.award = some A ∧
    ForcingAwardPost v out.market.rawScale (out.market.disagreementOwner row ref)
      (out.market.disagreementCenter row ref)
      (out.market.chart.cells (out.market.disagreementCell row ref)) (farCap k c) out.pieces A
  margin : 1 ≤ (32 * farCellConstant c / β) * (k : ℝ) ^ 6 *
    (out.market.disagreementHeight row ref / (8 * (k : ℝ) ^ 2))

theorem farSplitDialogue_checked (H : ChartTable k P) (row ref : Fin k) {β c : ℝ}
    (hβ : 0 < β) (hc : 0 < c) (hsmall : c ≤ 1 / 8)
    (hfail : β / (k : ℝ) ≤ histogramDiscrepancy H row ref)
    (v : Fin k → Valuation) (ledger : ∀ p, Sound v (H.cells p)) :
    Dialogue.Checked v (FarSplitPost v H row ref β c hsmall) (farSplitCharge k β c hsmall)
      (farSplitDialogue H row ref c hc hsmall v ledger) := by
  unfold farSplitDialogue farSplitCharge
  apply (prepareDisagreementMarket_checked H row ref _ (farCap_pos hc) (farCap_budget hsmall) v ledger).bind
  intro s post
  have parameters := far_market_parameters hβ hc hsmall hfail post
  have cost := farMarket_scan_bound hβ hc hsmall hfail post
  have gap : 0 < s.rawScale (s.disagreementOwner row ref) *
      total (s.disagreementOwner row ref) (s.chart.cells (s.disagreementCell row ref)) -
        s.rawScale (s.disagreementCenter row ref) *
          total (s.disagreementCenter row ref) (s.chart.cells (s.disagreementCell row ref)) := by
    rw [s.disagreement_oriented]
    exact parameters.1
  have check := forcingMenuDialogue_checked v s.rawScale (s.disagreementOwner row ref)
    (s.disagreementCenter row ref) (s.chart.cells (s.disagreementCell row ref))
    (post.sound _) (farCap k c) s.rawScale_positive gap (fun i => post.scaled_cap i _)
  have budget := cost.trans (Nat.le_ceil _)
  apply checked_raise _ (by exact_mod_cast budget)
  · simpa only [Nat.add_zero] using check.bind
      (fun out => .ret ⟨s, out.1, out.2⟩) (n := 0)
      (p' := FarSplitPost v H row ref β c hsmall)
      (fun out certified => .ret ⟨post, certified, parameters.2.1⟩)

end
end Cake.Cubic
