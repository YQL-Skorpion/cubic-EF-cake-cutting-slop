import Cake.Cubic.DrainReadTraining
import Cake.Cubic.SeededDialogueSafety

/-! The complete physical training read for a prepared drain. Only
recorded group values determine the selected Cut requests. -/

namespace Cake.Cubic.DrainTrialInput

open NearCubic NearCubic.Physical MeasureTheory
open scoped BigOperators ENNReal Classical
noncomputable section

variable {n m : ℕ} (D : DrainTrialInput n)

def trainingStock : DrainStockChart n := DrainStock.training D.scale D.groups

theorem trainingStock_sound {v : Fin n → Valuation} (V : D.Valid v)
    (h : Fin n) (g : Fin (D.trainingStock h).length) :
    Sound v ((D.trainingStock h).get g) :=
  V.groupSound h _ (DrainStock.training_mem D.scale D.groups h g)

theorem trainingStock_positive {v : Fin n → Valuation} (V : D.Valid v)
    (h : Fin n) : 0 < (D.trainingStock h).length := by
  have stock := (DrainStock.training_bounds D.scale D.groups V.population V.unitPositive
    V.unitSmall V.portfolio (fun h g mem => (V.groupBounds h g mem).2.1) h).1
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by have := V.population; omega)
  have positive : 0 < (∑ g, pricedRowValue D.scale h (DrainStock.chart D.scale D.groups h g)) :=
    (show 0 < 1 / (16 * (n : ℝ)) by positivity).trans_le stock
  by_contra! empty
  have cardZero : (D.trainingStock h).length = 0 := Nat.eq_zero_of_le_zero empty
  have nobody (g : D.Index h) : False := by
    have gval := g.isLt
    change g.val < (D.trainingStock h).length at gval
    omega
  have allZero : (∑ g, pricedRowValue D.scale h (DrainStock.chart D.scale D.groups h g)) = 0 :=
    Finset.sum_eq_zero (fun g _ => (nobody g).elim)
  linarith

def unflattenSeeds (seed : Fin (n*(m+m)) → UnitPoint) : DrainTrainingSeeds n m :=
  fun h j => seed (finProdFinEquiv (h,j))

theorem measurable_unflattenSeeds : Measurable (unflattenSeeds (n := n) (m := m)) :=
  measurable_pi_lambda _ (fun h => measurable_pi_lambda _ (fun j =>
    measurable_pi_apply (finProdFinEquiv (h,j))))

def trainingRead (stock : DrainStockChart n) (seed : Fin (n*(m+m)) → UnitPoint) :
    Dialogue (Fin n) (Fin n → Fin m → IndexedSample n) :=
  drainReadTraining stock (unflattenSeeds seed)

theorem borel_trainingRead :
    Dialogue.BorelFamily (fun p : DrainStockChart n × (Fin (n*(m+m)) → UnitPoint) =>
      trainingRead p.1 p.2) :=
  borel_drainReadTraining.comp (measurable_fst.prodMk (measurable_unflattenSeeds.comp measurable_snd))

def trainingMachine : TranscriptMachine (Fin n) (Dialogue.SeededState (n*(m+m)) (DrainStockChart n)) :=
  Dialogue.seededMachine (borel_trainingRead (m := m)) D.trainingStock (fun _ _ => ∅) (fun _ => ∅)

def trainingOutput {v : Fin n → Valuation} (π : ReplyPolicy v) :
    RandomTape → Fin n → Fin m → IndexedSample n :=
  Dialogue.seededOutput borel_trainingRead D.trainingStock (fun _ _ => ∅) (fun _ => ∅) π
    (fun _ _ => ⟨0,0,([],[])⟩) (n*(m*(n+1)))

theorem trainingOutput_valid {v : Fin n → Valuation} (V : D.Valid v) (π : ReplyPolicy v)
    (tape : RandomTape) :
    (∀ h j, ∃ g : D.Index h, (D.trainingOutput (m := m) π tape h j).1 = g.val ∧
      g = weightedTag (stockWeights h (DrainStock.chart D.scale D.groups h))
        ⟨0,D.trainingStock_positive V h⟩
        (trainingPair ((unflattenSeeds (SeedMachine.tapePrefix (n*(m+m)) tape)) h) j).1 ∧
      (D.trainingOutput π tape h j).2.Correct v h (DrainStock.chart D.scale D.groups h g)
        (trainingPair ((unflattenSeeds (SeedMachine.tapePrefix (n*(m+m)) tape)) h) j).2) ∧
      (D.trainingMachine (m := m)).compile.stopped π tape (n*(m+m) + n*(m*(n+1))) :=
  Dialogue.seededOutput_checked borel_trainingRead D.trainingStock (fun _ _ => ∅) (fun _ => ∅) π
    (fun _ _ => ⟨0,0,([],[])⟩) tape (fun seed =>
      drainReadTraining_checked D.trainingStock (unflattenSeeds seed) v (D.trainingStock_positive V)
        (D.trainingStock_sound V) (fun h g => total_nonneg v _ (D.trainingStock_sound V h g) h))

def observedTraining (nonempty : ∀ h, 0 < (D.trainingStock h).length)
    (out : Fin n → Fin m → IndexedSample n) : D.SampleInput (fun _ => Fin m) where
  table h :=
    { group j := if fits : (out h j).1 < (D.trainingStock h).length then ⟨(out h j).1,fits⟩
        else ⟨0,nonempty h⟩
      stock := DrainStock.chart D.scale D.groups h
      left j := (out h j).2.pieces.1
      right j := (out h j).2.pieces.2
      mark j := (out h j).2.point }
  draws := fun _ => Finset.univ

theorem observedTraining_valid {v : Fin n → Valuation} (V : D.Valid v) (π : ReplyPolicy v)
    (tape : RandomTape) :
    (D.observedTraining (D.trainingStock_positive V)
      (D.trainingOutput (m := m) π tape)).Valid (v := v) := by
  refine ⟨fun h => ⟨D.trainingStock_sound V h, ?_⟩, fun _ _ => rfl⟩
  intro j
  obtain ⟨g, recorded, _, correct⟩ := (D.trainingOutput_valid V π tape).1 h j
  have fits : (D.trainingOutput (m := m) π tape h j).1 < (D.trainingStock h).length :=
    recorded.symm ▸ g.isLt
  have groupEq : ((D.observedTraining (D.trainingStock_positive V)
        (D.trainingOutput (m := m) π tape)).table h).group j = g := by
    apply Fin.ext
    simpa only [observedTraining, dif_pos fits] using recorded
  rw [groupEq]
  exact correct.2.2

end
end Cake.Cubic.DrainTrialInput
