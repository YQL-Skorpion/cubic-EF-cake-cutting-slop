import Cake.Cubic.FarDrainData
import Cake.Cubic.IndependentDrainEntry
import Cake.Cubic.MarketFeasible

/-! The numerical packet at the deterministic failed-histogram exit.
It is prepared with the scanned cell excluded from the old private stock. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue Market Market.RecordedMarket
open MeasureTheory Set Finset
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} [NeZero n] {P : Type} [Fintype P]

local instance farPacketFinsets : MeasurableSpace (Finset (Fin n)) := ⊤

def farConstant : ℝ := 1/16777216

theorem farConstant_pos : 0 < farConstant := by norm_num [farConstant]
theorem farConstant_small : farConstant ≤ 1/8 := by norm_num [farConstant]
theorem farCap_eq_priceUnit : farCap n farConstant = DrainParameters.priceUnit n := by
  unfold farCap farConstant DrainParameters.priceUnit
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

def farPacketOfOutput {u : ℝ} (row ref : Fin n) (out : FarSplitOutput n u) :
    Option (FarDrainData n) :=
  out.award.map (fun A =>
    forcingDrainPacket out.market (out.market.disagreementCell row ref) (out.market.disagreementOwner row ref)
      (out.market.disagreementCenter row ref) (out.pieces,A))

def farAfterMarket {a : ℝ} (s : RecordedMarket n a) (row ref : Fin n) :
    Dialogue (Fin n) (Option (FarDrainData n)) :=
  (forcingMenuDialogue s.rawScale (s.disagreementOwner row ref) (s.disagreementCenter row ref)
    (s.chart.cells (s.disagreementCell row ref)) (farCap n farConstant)).bind fun out =>
    .ret (out.2.map fun A => forcingDrainPacket s (s.disagreementCell row ref)
      (s.disagreementOwner row ref) (s.disagreementCenter row ref) (out.1,A))

private theorem borel_finite_parameter {X J Y : Type*} [MeasurableSpace X] [MeasurableSpace J]
    [Fintype J] [MeasurableSingletonClass J] [MeasurableSpace Y]
    {d : J → X → Dialogue (Fin n) Y} (byTag : ∀ j, BorelFamily (d j)) :
    BorelFamily (fun z : J × X => d z.1 z.2) := by
  intro start fuel
  have joint : Measurable (fun z : J × (X × AnswerTape) => ((d z.1 z.2.1).replay z.2.2 start fuel).observation) :=
    measurable_from_prod_countable_right (fun j => byTag j start fuel)
  exact joint.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))

def farFixedInput [DecidableEq P] {a : ℝ} (ha : 0 < a) (p : P) (C : ChartTable n P) :
    (Fin n → ℝ) × List (Cell n) :=
  ((ofChart C ha).rawScale,C.cells p)

theorem measurable_farFixedInput [DecidableEq P] {a : ℝ} (ha : 0 < a) (p : P) :
    Measurable (farFixedInput (n := n) ha p) :=
  (measurable_rawScale ha).prodMk (measurable_chartTable_cells p)

abbrev FarFixedOutput (n : ℕ) := List (List (Cell n)) × Option (ForcingAward n)

def farFixedRead [DecidableEq P] {a : ℝ} (ha : 0 < a) (tag : P × Fin n × Fin n) :
    ChartTable n P → Dialogue (Fin n) (FarFixedOutput n) :=
  (fun z : (Fin n → ℝ) × List (Cell n) =>
    forcingMenuDialogue z.1 tag.2.1 tag.2.2 z.2 (farCap n farConstant)) ∘ farFixedInput ha tag.1

theorem borel_farFixedRead [DecidableEq P] {a : ℝ} (ha : 0 < a) (tag : P × Fin n × Fin n) :
    BorelFamily (farFixedRead ha tag) :=
  (borel_forcingMenuDialogue tag.2.1 tag.2.2 (farCap n farConstant)).comp (measurable_farFixedInput ha tag.1)

def farFixedOutput [DecidableEq P] {a : ℝ} (ha : 0 < a) (tag : P × Fin n × Fin n)
    (z : ChartTable n P × FarFixedOutput n) : Option (FarDrainData n) :=
  z.2.2.map fun A => forcingDrainFixed z.1 ha tag.1 tag.2.1 tag.2.2 (z.2.1,A)

theorem measurable_farFixedOutput [DecidableEq P] {a : ℝ} (ha : 0 < a) (tag : P × Fin n × Fin n) :
    Measurable (farFixedOutput ha tag) := by
  let S := ChartTable n P
  let V := List (List (Cell n))
  let A := ForcingAward n
  letI : MeasurableSpace P := ⊤
  letI : MeasurableSingletonClass P := ⟨fun _ => trivial⟩
  let f : (S × V) × A → FarDrainData n := fun z =>
    forcingDrainFixed z.1.1 ha tag.1 tag.2.1 tag.2.2 (z.1.2,z.2)
  let pack : (S × V) × A → S × ForcingResult n := fun z => (z.1.1,z.1.2,z.2)
  have packM : Measurable pack := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have orig := measurable_forcingDrainFixed (n := n) (P := P) ha tag.1 tag.2.1 tag.2.2
  have fM : Measurable f := by
    have eq : f = (fun z : S × ForcingResult n => forcingDrainFixed z.1 ha tag.1 tag.2.1 tag.2.2 z.2) ∘ pack := by
      unfold f pack Function.comp
      rfl
    rw [eq]
    exact orig.comp packM
  let arg : S × (V × Option A) → (S × V) × Option A := fun z => ((z.1,z.2.1),z.2.2)
  have argM : Measurable arg := (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  have eq : farFixedOutput ha tag = (fun z : (S × V) × Option A =>
      z.2.map (fun a => f (z.1,a))) ∘ arg := by
    unfold farFixedOutput f arg Function.comp
    rfl
  rw [eq]
  exact (measurable_option_map_with fM).comp argM

def farFixedChart [DecidableEq P] {a : ℝ} (ha : 0 < a) (tag : P × Fin n × Fin n) (C : ChartTable n P) :
    Dialogue (Fin n) (Option (FarDrainData n)) :=
  (farFixedRead ha tag C).bind (fun out => .ret (farFixedOutput ha tag (C,out)))

theorem borel_farFixedChart [DecidableEq P] {a : ℝ} (ha : 0 < a) (tag : P × Fin n × Fin n) :
    BorelFamily (farFixedChart ha tag) :=
  (borel_farFixedRead ha tag).bind (BorelFamily.ret (measurable_farFixedOutput ha tag))

theorem borel_farAfterMarket {a : ℝ} (ha : 0 < a) (row ref : Fin n) :
    ChartContinuationBorel ha (fun s => farAfterMarket s row ref) := by
  intro Q _ _
  letI : MeasurableSpace Q := ⊤
  letI : MeasurableSingletonClass Q := ⟨fun _ => trivial⟩
  let S := ChartTable n Q
  let tag (C : S) : Q × Fin n × Fin n :=
    ((ofChart C ha).disagreementCell row ref,(ofChart C ha).disagreementOwner row ref,
      (ofChart C ha).disagreementCenter row ref)
  have tags : Measurable tag := (measurable_disagreementCell ha row ref).prodMk
    ((measurable_disagreementOwner ha row ref).prodMk (measurable_disagreementCenter ha row ref))
  have borel := (borel_finite_parameter (borel_farFixedChart ha)).comp (tags.prodMk measurable_id)
  convert borel using 1
  rfl

def farPrepare (H : ChartTable n P) (row ref : Fin n) :
    Dialogue (Fin n) (Option (FarDrainData n)) :=
  (prepareDialogue _ (farCap_pos farConstant_pos) (farCap_budget farConstant_small)
    (ofChart (cachedSubbanks H row ref) (div_pos budget_pos (by norm_num)))).bind
      (fun s => farAfterMarket s row ref)

theorem borel_farPrepare (row ref : Fin n) : BorelFamily (fun H : ChartTable n P => farPrepare H row ref) :=
  (borel_prepareDialogue_bind _ (farCap_pos farConstant_pos) (farCap_budget farConstant_small)
    _ (borel_farAfterMarket (div_pos (farCap_pos farConstant_pos) (by norm_num)) row ref) Bool).comp
      (measurable_cachedSubbanks row ref)

theorem farPrepare_eq {v : Fin n → Valuation} (H : ChartTable n P) (row ref : Fin n)
    (cached : ∀ p, Sound v (H.cells p)) :
    farPrepare H row ref =
      (farSplitDialogue H row ref farConstant farConstant_pos farConstant_small v cached).bind
        (fun out => .ret (farPacketOfOutput row ref out)) := by
  unfold farPrepare farSplitDialogue initialDisagreementMarket
  rw [cachedSubbanks_eq H row ref cached, dialogue_bind_assoc]
  congr
  funext s
  unfold farAfterMarket
  rw [dialogue_bind_assoc]
  rfl

structure FarReady (v : Fin n → Valuation) (H : ChartTable n P) (row ref : Fin n) (β : ℝ)
    (data : FarDrainData n) : Prop where
  first : ∃ out : FarSplitOutput n (farCap n farConstant), FarSplitPost v H row ref β farConstant farConstant_small out ∧
    farPacketOfOutput row ref out = some data

theorem farPrepare_checked {v : Fin n → Valuation} (H : ChartTable n P) (row ref : Fin n) {β : ℝ}
    (hβ : 0 < β) (large : β / n ≤ histogramDiscrepancy H row ref) (cached : ∀ p, Sound v (H.cells p)) :
    Dialogue.Checked v (fun p => ∃ data, p = some data ∧ FarReady v H row ref β data)
      (farSplitCharge n β farConstant farConstant_small) (farPrepare H row ref) := by
  rw [farPrepare_eq H row ref cached]
  simpa only [Nat.add_zero] using
    (farSplitDialogue_checked H row ref hβ farConstant_pos farConstant_small large v cached).bind
      (n := 0) (fun out => .ret (farPacketOfOutput row ref out)) (fun out checked => .ret (by
        obtain ⟨A,existsA,cert⟩ := checked.award
        refine ⟨forcingDrainPacket out.market (out.market.disagreementCell row ref)
          (out.market.disagreementOwner row ref) (out.market.disagreementCenter row ref) (out.pieces,A),?_,?_⟩
        · unfold farPacketOfOutput
          rw [existsA]
          rfl
        · exact ⟨out,checked,by unfold farPacketOfOutput; rw [existsA]; rfl⟩))

theorem farPrepare_feasible {v : Fin n → Valuation} (H : ChartTable n P) (row ref : Fin n) {β : ℝ}
    (hβ : 0 < β) (large : β / n ≤ histogramDiscrepancy H row ref) (cached : ∀ p, Sound v (H.cells p)) :
    Dialogue.Feasible v (farPrepare H row ref) := by
  unfold farPrepare
  rw [cachedSubbanks_eq H row ref cached]
  have market := prepareDisagreementMarket_checked H row ref _ (farCap_pos farConstant_pos)
    (farCap_budget farConstant_small) v cached
  apply (prepareDialogue_feasible _ (farCap_pos farConstant_pos) (farCap_budget farConstant_small)
    (initialDisagreementMarket H row ref v cached) (initialDisagreementMarket_sound H row ref v cached)).bind_checked market
  intro s cert
  have gap := (far_market_parameters hβ farConstant_pos farConstant_small large cert).1
  have positive : 0 < forcingStep s.rawScale (s.disagreementOwner row ref) (s.disagreementCenter row ref)
      (s.chart.cells (s.disagreementCell row ref)) := by
    rw [forcingStep, s.forcingStepScaled]
    have h : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    exact div_pos (div_pos gap (by positivity)) (s.rawScale_positive _)
  unfold farAfterMarket forcingMenuDialogue
  exact ((forcingPieces_feasible s.rawScale _ _ _ (cert.sound _) positive).bind_all _ (fun _ => .ret _)).bind_all
    _ (fun _ => .ret _)

end
end Cake.Cubic
