import Cake.Cubic.ChartTrainingMachine
import Cake.Cubic.ChartSampleFeasible
import Cake.Cubic.TrainingFeatures
import Cake.Cubic.WeightedSampling

/-! Each training observation selects a finite stock group with its
recorded mass weight and prices one value-uniform point in that group.
The result carries the chosen group and its two complementary pieces. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical MeasureTheory Set
open scoped ENNReal BigOperators Classical
noncomputable section

variable {n g m : ℕ}

theorem measurable_weightedTag_joint (fallback : Fin g) :
    Measurable (fun p : (Fin g → ℝ) × UnitPoint => weightedTag p.1 fallback p.2) := by
  have h (j : Fin g) : MeasurableSet {p : (Fin g → ℝ) × UnitPoint | p.2 ∈ tagInterval p.1 j} := by
    have lo : Measurable (fun p : (Fin g → ℝ) × UnitPoint => tagLower p.1 j) := by
      unfold tagLower
      exact Finset.measurable_sum _ (fun l _ => (measurable_pi_apply l).comp measurable_fst)
    have hi : Measurable (fun p : (Fin g → ℝ) × UnitPoint => tagUpper p.1 j) := by
      unfold tagUpper
      exact Finset.measurable_sum _ (fun l _ => (measurable_pi_apply l).comp measurable_fst)
    have coord : Measurable (fun p : (Fin g → ℝ) × UnitPoint => p.2.val) :=
      measurable_subtype_coe.comp measurable_snd
    exact (measurableSet_lt lo coord).inter (measurableSet_le coord hi)
  have measured (priority : List (Fin g)) :=
    measurable_selectFirst (pass := fun j (p : (Fin g → ℝ) × UnitPoint) => p.2 ∈ tagInterval p.1 j)
      h (value := fun j _ => j) (fun _ => measurable_const) (fallback := fun _ => fallback)
      measurable_const priority
  convert measured (Finset.univ : Finset (Fin g)).toList using 1
  funext p
  unfold weightedTag
  generalize (Finset.univ : Finset (Fin g)).toList = priority
  induction priority with
  | nil => rfl
  | cons j js ih => simp [selectFirst, ih]

abbrev Stock (g n : ℕ) := Fin g → List (Cell n)
abbrev GroupedSample (g n : ℕ) := Fin g × PricedChartSample n

def stockWeights (i : Fin n) (stock : Stock g n) (j : Fin g) : ℝ :=
  total i (stock j) / ∑ l, total i (stock l)

theorem measurable_stockWeights (i : Fin n) : Measurable (stockWeights (g := g) i) := by
  apply measurable_pi_lambda
  intro j
  have value (l : Fin g) : Measurable (fun stock : Stock g n => total i (stock l)) :=
    (measurable_chart_total i).comp (measurable_pi_apply l)
  exact (value j).div (Finset.measurable_sum _ (fun l _ => value l))

def groupedSample (i : Fin n) (fallback : Fin g) (stock : Stock g n)
    (seed : UnitPoint × UnitPoint) : Dialogue (Fin n) (GroupedSample g n) :=
  let tag := weightedTag (stockWeights i stock) fallback seed.1
  (pricedChartSample i (stock tag) seed.2).bind fun point => .ret (tag, point)

set_option maxHeartbeats 1200000 in
theorem borel_groupedSample (i : Fin n) (fallback : Fin g) :
    Dialogue.BorelFamily (fun p : Stock g n × (UnitPoint × UnitPoint) =>
      groupedSample i fallback p.1 p.2) := by
  let Input := Stock g n × (UnitPoint × UnitPoint)
  let tag (p : Input) := weightedTag (stockWeights i p.1) fallback p.2.1
  have weightAndSeed : Measurable (fun p : Input => (stockWeights i p.1, p.2.1)) :=
    (((measurable_stockWeights (g := g) i).comp measurable_fst).prodMk measurable_snd.fst)
  have tagMeas : Measurable tag := (measurable_weightedTag_joint fallback).comp weightAndSeed
  have lookup : Measurable (fun z : Fin g × Stock g n => z.2 z.1) :=
    measurable_from_prod_countable_right (fun j => measurable_pi_apply j)
  have read : Dialogue.BorelFamily (fun p : Input => pricedChartSample i (p.1 (tag p)) p.2.2) :=
    (borel_pricedChartSample i).comp ((lookup.comp (tagMeas.prodMk measurable_fst)).prodMk measurable_snd.snd)
  have wrap : Dialogue.BorelFamily (fun z : Input × PricedChartSample n =>
      Dialogue.ret (ι := Fin n) (tag z.1, z.2)) :=
    Dialogue.BorelFamily.ret ((tagMeas.comp measurable_fst).prodMk measurable_snd)
  exact read.bind (f := fun p a => Dialogue.ret (tag p, a)) wrap

theorem groupedSample_checked (v : Fin n → Valuation) (i : Fin n) (fallback : Fin g)
    (stock : Stock g n) (sound : ∀ j, Sound v (stock j)) (nonnegative : ∀ j, 0 ≤ total i (stock j))
    (seed : UnitPoint × UnitPoint) :
    Dialogue.Checked v (fun out : GroupedSample g n =>
      out.1 = weightedTag (stockWeights i stock) fallback seed.1 ∧
        out.2.Correct v i (stock out.1) seed.2) (n+1) (groupedSample i fallback stock seed) := by
  let tag := weightedTag (stockWeights i stock) fallback seed.1
  simpa only [groupedSample, Nat.add_zero] using
    (pricedChartSample_checked v i (stock tag) (sound tag) (nonnegative tag) seed.2).bind
      (n := 0) (p' := fun out : GroupedSample g n => out.1 = tag ∧ out.2.Correct v i (stock out.1) seed.2)
      (fun o => .ret (tag,o)) (fun _ correct => .ret ⟨rfl,correct⟩)

theorem groupedSample_feasible (v : Fin n → Valuation) (i : Fin n) (fallback : Fin g)
    (stock : Stock g n) (sound : ∀ j, Sound v (stock j)) (nonnegative : ∀ j, 0 ≤ total i (stock j))
    (seed : UnitPoint × UnitPoint) :
    Dialogue.Feasible v (groupedSample i fallback stock seed) := by
  apply (pricedChartSample_feasible v i _ (sound _) (nonnegative _) _).bind_all
  intro
  exact .ret _

def trainingPair (seed : Fin (m+m) → UnitPoint) (a : Fin m) : UnitPoint × UnitPoint :=
  (seed (Fin.castAdd m a), seed (Fin.natAdd m a))

theorem measurable_trainingPair (a : Fin m) :
    Measurable (fun seed => trainingPair seed a) :=
  (measurable_pi_apply (Fin.castAdd m a)).prodMk (measurable_pi_apply (Fin.natAdd m a))

def groupedTraining (i : Fin n) (fallback : Fin g) (stock : Stock g n)
    (seed : Fin (m+m) → UnitPoint) : Dialogue (Fin n) (Fin m → GroupedSample g n) :=
  Dialogue.gather m (fun a => groupedSample i fallback stock (trainingPair seed a))

theorem borel_groupedTraining (i : Fin n) (fallback : Fin g) :
    Dialogue.BorelFamily (fun p : Stock g n × (Fin (m+m) → UnitPoint) =>
      groupedTraining i fallback p.1 p.2) :=
  borel_gather m _ (fun j => (borel_groupedSample i fallback).comp
    (measurable_fst.prodMk ((measurable_trainingPair j).comp measurable_snd)))

theorem groupedTraining_checked (v : Fin n → Valuation) (i : Fin n) (fallback : Fin g)
    (stock : Stock g n) (sound : ∀ j, Sound v (stock j)) (nonnegative : ∀ j, 0 ≤ total i (stock j))
    (seed : Fin (m+m) → UnitPoint) :
    Dialogue.Checked v (fun out : Fin m → GroupedSample g n =>
      ∀ a, (out a).1 = weightedTag (stockWeights i stock) fallback (trainingPair seed a).1 ∧
        (out a).2.Correct v i (stock (out a).1) (trainingPair seed a).2) (m*(n+1))
      (groupedTraining i fallback stock seed) :=
  Dialogue.gather_checked v m (n+1) _ _ (fun j =>
    groupedSample_checked v i fallback stock sound nonnegative (trainingPair seed j))

def groupedTrainingMachine (i : Fin n) (fallback : Fin g) (stock : Stock g n) :
    TranscriptMachine (Fin n) (Dialogue.SeededState (m+m) (Stock g n)) :=
  Dialogue.seededMachine (borel_groupedTraining (m := m) i fallback) stock (fun _ _ => ∅) (fun _ => ∅)

def groupedTrainingOutput (i : Fin n) (fallback : Fin g) (stock : Stock g n) {v : Fin n → Valuation}
    (π : ReplyPolicy v) : RandomTape → Fin m → GroupedSample g n :=
  Dialogue.seededOutput (borel_groupedTraining (m := m) i fallback) stock (fun _ _ => ∅) (fun _ => ∅)
    π (fun _ => ⟨fallback,0,([],[])⟩) (m*(n+1))

theorem measurable_groupedTrainingOutput (i : Fin n) (fallback : Fin g) (stock : Stock g n)
    {v : Fin n → Valuation} (π : ReplyPolicy v) :
    Measurable (groupedTrainingOutput (m := m) i fallback stock π) :=
  Dialogue.measurable_seededOutput (borel_groupedTraining i fallback) stock _ _ π _ (m*(n+1))

def groupedFeatureTable (stock : Stock g n) (output : Fin m → GroupedSample g n) :
    TrainingFeatureTable (Fin m) (Fin g) n where
  group a := (output a).1
  stock := stock
  left a := (output a).2.pieces.1
  right a := (output a).2.pieces.2
  mark a := (output a).2.point

theorem groupedTrainingOutput_correct (i : Fin n) (fallback : Fin g) (stock : Stock g n)
    {v : Fin n → Valuation} (π : ReplyPolicy v) (sound : ∀ j, Sound v (stock j))
    (nonnegative : ∀ j, 0 ≤ total i (stock j)) (tape : RandomTape) :
    let output : Fin m → GroupedSample g n := groupedTrainingOutput i fallback stock π tape
    (∀ a, (output a).1 = weightedTag (stockWeights i stock) fallback (tape a.val) ∧
      (output a).2.Correct v i (stock (output a).1) (tape (m+a.val))) ∧
      (groupedTrainingMachine (m := m) i fallback stock).compile.stopped π tape (m+m + m*(n+1)) := by
  let post (seed : Fin (m+m) → UnitPoint) (out : Fin m → GroupedSample g n) :=
    ∀ a, (out a).1 = weightedTag (stockWeights i stock) fallback (trainingPair seed a).1 ∧
      (out a).2.Correct v i (stock (out a).1) (trainingPair seed a).2
  exact Dialogue.seededOutput_checked (borel_groupedTraining i fallback) stock _ _ π _ tape
    (post := post) (fun u => groupedTraining_checked v i fallback stock sound nonnegative u)

theorem groupedTrainingOutput_features_valid (i : Fin n) (fallback : Fin g) (stock : Stock g n)
    {v : Fin n → Valuation} (π : ReplyPolicy v) (sound : ∀ j, Sound v (stock j))
    (nonnegative : ∀ j, 0 ≤ total i (stock j)) (tape : RandomTape) :
    (groupedFeatureTable stock (groupedTrainingOutput (m := m) i fallback stock π tape)).Valid v :=
  ⟨sound, fun a => ((groupedTrainingOutput_correct i fallback stock π sound nonnegative tape).1 a).2.2.2⟩

end
end Cake.Cubic
