import Cake.Cubic.MarketMeasurablePrepare
import Cake.Cubic.DrainCouponFeasible

/-! Cut feasibility of the actual market preparation on every legal
reply transcript. -/

namespace Cake.Cubic.Market.RecordedMarket

open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Dialogue
noncomputable section

variable {n : ℕ} [NeZero n] {a : ℝ} {v : Fin n → Valuation}

theorem queryHalve_feasible (s : RecordedMarket n a) (ha : 0 < a) (p : s.Cell) (owner : Fin n)
    (cached : s.sound v) : Feasible v (s.queryHalve ha p owner) := by
  have totalNonnegative := s.chart.cell_nonneg owner p
  unfold queryHalve ChartTable.halves
  apply (chartSplit_feasible v owner (s.chart.cells p) (cached p) _ (by linarith) (by linarith)).bind_all
  intro out
  split <;> exact .ret _

theorem runEpoch_feasible (ha : 0 < a) (fuel : ℕ) (s : RecordedMarket n a)
    (cached : s.sound v) : Feasible v (runEpoch ha fuel s) := by
  induction fuel generalizing s with
  | zero => exact .ret _
  | succ fuel ih =>
    rw [runEpoch]
    cases cut : s.oversized with
    | none => exact .ret _
    | some p =>
      let owner := s.tightOwner p
      apply (s.queryHalve_feasible ha p owner cached).bind_checked
        (s.queryHalve_checked ha p owner v cached)
      rintro _ ⟨out, actual, rfl⟩
      exact ih _ (s.chart.refine_sound actual cached)

theorem dyadicDialogue_feasible (w : ℝ) (hw : 0 < w) (m : ℕ)
    (s : RecordedMarket n (dyadicCap w m / 4)) (low : dyadicCap w m ≤ budget (Fin n))
    (cached : s.sound v) (capped : s.Capped) :
    Feasible v (dyadicDialogue w hw m s) := by
  induction m with
  | zero => exact .ret _
  | succ m ih =>
    let ha : 0 < dyadicCap w m / 4 := div_pos (dyadicCap_pos hw m) (by norm_num)
    have top : 0 < dyadicCap w (m+1) := dyadicCap_pos hw _
    have prev : 0 < dyadicCap w m := dyadicCap_pos hw _
    have twice := dyadicCap_succ w m
    have cap (p : s.Cell) : s.price p ≤ dyadicCap w (m+1) := by
      have h := capped p
      change _ ≤ 4 * (dyadicCap w (m+1) / 4) at h
      linarith
    have market := halvingPriceCap_checked_full (div_pos top (by norm_num)) ha
      (by linarith only [low, prev, twice]) top (by linarith only [twice]) v s cached cap
    rw [dyadicDialogue]
    apply (runEpoch_feasible ha _ (s.changeTariff ha) cached).bind_checked market
    intro t valid
    have earlier := (dyadicCap_monotone hw.le (Nat.le_succ m)).trans low
    exact ih t earlier valid.sound valid.capped

theorem prepareDialogue_feasible (w : ℝ) (hw : 0 < w) (bound : w ≤ budget (Fin n))
    (s : RecordedMarket n (budget (Fin n) / 4)) (cached : s.sound v) :
    Feasible v (prepareDialogue w hw bound s) := by
  let b := budget (Fin n)
  let m := dyadicIndex b w bound
  let ha : 0 < dyadicCap w m / 4 := div_pos (dyadicCap_pos hw m) (by norm_num)
  have bPos : 0 < b := budget_pos
  have bottom : dyadicCap w m ≤ b := dyadicIndex_lower bound
  have top : b ≤ 2 * dyadicCap w m := dyadicIndex_upper hw bound
  have dyadicPositive := dyadicCap_pos hw m
  unfold prepareDialogue
  apply (runEpoch_feasible (div_pos bPos (by norm_num)) _ s cached).bind_checked
    (initialPriceCap_checked_full v s cached)
  intro start initial
  have cap (p : start.Cell) : start.price p ≤ b := by
    have h := initial.capped p
    change _ ≤ 4 * (b / 4) at h
    linarith
  have middle := halvingPriceCap_checked_full (div_pos bPos (by norm_num)) ha
    (by linarith only [bottom, dyadicPositive]) bPos (by linarith only [top])
    v start initial.sound cap
  apply (runEpoch_feasible ha _ (start.changeTariff ha) initial.sound).bind_checked middle
  intro t valid
  exact dyadicDialogue_feasible w hw m t bottom valid.sound valid.capped

end
end Cake.Cubic.Market.RecordedMarket
