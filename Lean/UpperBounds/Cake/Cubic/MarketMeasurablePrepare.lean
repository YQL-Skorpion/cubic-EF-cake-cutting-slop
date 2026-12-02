import Cake.Cubic.MarketMeasurableEpoch
import Batteries.Tactic.OpenPrivate

/-! Replay through the whole dyadic market preparation, including
tariff changes and a measurable continuation on the final chart. -/

namespace Cake.Cubic.Market.RecordedMarket

open NearCubic NearCubic.Dialogue MeasureTheory
noncomputable section

open private changeParameter from Cake.Cubic.MarketPhysicalPrepare

variable {k : ℕ} [NeZero k] {Y : Type*} [MeasurableSpace Y]

private theorem changeParameter_ofChart {a b : ℝ} (h : a = b)
    {P : Type} [Fintype P] [DecidableEq P] (C : ChartTable k P) (ha : 0 < a) (hb : 0 < b) :
    changeParameter h (ofChart C ha) = ofChart C hb := by
  subst b
  rfl

theorem borel_dyadicDialogue_bind (u : ℝ) (hu : 0 < u) (steps : ℕ)
    (finish : RecordedMarket k (u / 4) → Dialogue (Fin k) Y)
    (hf : ChartContinuationBorel (div_pos hu (by norm_num)) finish) :
    ChartContinuationBorel (div_pos (dyadicCap_pos hu steps) (by norm_num))
      (fun s => (dyadicDialogue u hu steps s).bind finish) := by
  induction steps with
  | zero =>
    intro P _ _
    have base := hf P
    convert base using 1
    funext C
    change ((dyadicDialogue u hu 0 (ofChart C _)).bind finish) = _
    rw [dyadicDialogue, Dialogue.bind, changeParameter_ofChart (hb := div_pos hu (by norm_num))]
  | succ m ih =>
    intro P _ _
    have ha : 0 < dyadicCap u m / 4 := div_pos (dyadicCap_pos hu m) (by norm_num)
    have epoch := borel_runEpoch_bind ha (halvingFuel (dyadicCap u (m + 1))) _ ih P
    convert epoch using 1
    funext C
    change ((dyadicDialogue u hu (m + 1) (ofChart C _)).bind finish) = _
    rw [dyadicDialogue, dialogue_bind_assoc]
    rfl

theorem borel_prepareDialogue_bind (u : ℝ) (hu : 0 < u) (hub : u ≤ budget (Fin k))
    (finish : RecordedMarket k (u / 4) → Dialogue (Fin k) Y)
    (hf : ChartContinuationBorel (div_pos hu (by norm_num)) finish) :
    ChartContinuationBorel (div_pos budget_pos (by norm_num))
      (fun s => (prepareDialogue u hu hub s).bind finish) := by
  let m := dyadicIndex (budget (Fin k)) u hub
  have ha : 0 < dyadicCap u m / 4 := div_pos (dyadicCap_pos hu m) (by norm_num)
  let series (s : RecordedMarket k (dyadicCap u m / 4)) := (dyadicDialogue u hu m s).bind finish
  have dyadic := borel_dyadicDialogue_bind u hu m finish hf
  let adjust (s : RecordedMarket k (budget (Fin k) / 4)) :=
    (runEpoch ha (halvingFuel (budget (Fin k))) (s.changeTariff ha)).bind series
  have hAdjust : ChartContinuationBorel (div_pos budget_pos (by norm_num)) adjust := by
    intro P _ _
    exact borel_runEpoch_bind ha (halvingFuel (budget (Fin k))) series dyadic P
  intro P _ _
  have prep := borel_runEpoch_bind (div_pos budget_pos (by norm_num))
    (initialFuel k) adjust hAdjust P
  convert prep using 1
  funext C
  simp only [prepareDialogue, dialogue_bind_assoc, adjust, series, m]

/-- Values, prices and ownership shares from a prepared market in the
order of its finite set of cells. This read takes no additional queries. -/
abbrev MarketSnapshot (k : ℕ) :=
  (Fin k → ℝ) × List (List (Physical.Cell k) × (ℝ × (Fin k → ℝ)))

def snapshot {a : ℝ} (s : RecordedMarket k a) : MarketSnapshot k :=
  (fun i => s.clearing.scale i / s.chart.rowTotal i,
    (Finset.univ : Finset s.Cell).toList.map fun p =>
      (s.chart.cells p, s.price p, fun i => s.clearing.fraction i p))

private theorem measurable_map_fixed {D X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (ls : List D) {f : D → X → Z} (hf : ∀ j, Measurable (f j)) :
    Measurable (fun x => ls.map (fun d => f d x)) := by
  induction ls with
  | nil => exact measurable_const
  | cons j js ih => exact measurable_list_cons.comp ((hf j).prodMk ih)

theorem measurable_snapshot {a : ℝ} (ha : 0 < a) {P : Type} [Fintype P] [DecidableEq P] :
    Measurable (fun C : ChartTable k P => (ofChart C ha).snapshot) := by
  have scale : Measurable (fun C : ChartTable k P =>
      fun i : Fin k => (ofChart C ha).clearing.scale i / C.rowTotal i) :=
    measurable_pi_lambda _ fun i => (measurable_ofChart_scale ha i).div (measurable_chartTable_total i)
  have cell (p : P) : Measurable (fun C : ChartTable k P =>
      (C.cells p, (ofChart C ha).price p, fun i => (ofChart C ha).clearing.fraction i p)) := by
    apply (measurable_chartTable_cells p).prodMk
    apply (measurable_ofChart_price ha p).prodMk
    apply measurable_pi_lambda
    intro i
    change Measurable (fun C : ChartTable k P => reconstructedFraction a (selectedVector C.numeric.raw a) i p)
    exact measurable_selectedFraction (fun C : ChartTable k P => C.numeric.raw) (fun _ => a)
      measurable_chartTable_raw measurable_const i p
  change Measurable (fun C : ChartTable k P => ((fun i => (ofChart C ha).clearing.scale i / C.rowTotal i),
    (Finset.univ : Finset P).toList.map (fun p =>
      (C.cells p, (ofChart C ha).price p, fun i => (ofChart C ha).clearing.fraction i p))))
  exact scale.prodMk (measurable_map_fixed (Finset.univ : Finset P).toList cell)

theorem borel_prepareDialogue_snapshot (u : ℝ) (hu : 0 < u) (hub : u ≤ budget (Fin k))
    {P : Type} [Fintype P] [DecidableEq P] :
    BorelFamily (fun C : ChartTable k P =>
      (prepareDialogue u hu hub (ofChart C (div_pos budget_pos (by norm_num)))).bind
        (fun s => Dialogue.ret s.snapshot)) := by
  have hf : ChartContinuationBorel (div_pos hu (by norm_num))
      (fun (s : RecordedMarket k (u / 4)) => Dialogue.ret (ι := Fin k) s.snapshot) := by
    intro Q _ _
    exact BorelFamily.ret (measurable_snapshot (div_pos hu (by norm_num)))
  exact borel_prepareDialogue_bind u hu hub _ hf P

end
end Cake.Cubic.Market.RecordedMarket
