import Cake.Cubic.GroupedTraining
import Cake.Cubic.DrainTrialEntry

/-! Read all centers' stock training observations. Stock lengths can
change with the recorded market. Each priced observation retains its
ordinal within that center's original stock. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical MeasureTheory
open scoped Classical
noncomputable section

variable {n m : ℕ}

abbrev IndexedSample (n : ℕ) := ℕ × PricedChartSample n
abbrev DrainStockChart (n : ℕ) := Fin n → List (PricedGroup n)
abbrev DrainTrainingSeeds (n m : ℕ) := Fin n → Fin (m+m) → UnitPoint

def groupedTrainingList (h : Fin n) (stock : List (PricedGroup n)) (seed : Fin (m+m) → UnitPoint) :
    Dialogue (Fin n) (Fin m → IndexedSample n) :=
  if positive : 0 < stock.length then
    (groupedTraining h ⟨0,positive⟩ stock.get seed).bind fun out =>
      .ret (fun j => ((out j).1.val, (out j).2))
  else .ret (fun _ => ⟨0,0,([],[])⟩)

private theorem groupedTrainingList_of_length (h : Fin n) (stock : List (PricedGroup n))
    {k : ℕ} (same : stock.length = k) (values : Fin k → PricedGroup n)
    (agrees : ∀ j, stock.get (j.cast same.symm) = values j) (positive : 0 < k)
    (seed : Fin (m+m) → UnitPoint) :
    groupedTrainingList h stock seed =
      (groupedTraining h ⟨0,positive⟩ values seed).bind fun out =>
        .ret (fun j => ((out j).1.val, (out j).2)) := by
  subst k
  have sameGet : stock.get = values := funext (fun j => agrees j)
  rw [groupedTrainingList, dif_pos positive, sameGet]

theorem borel_groupedTrainingList (h : Fin n) :
    Dialogue.BorelFamily (fun z : List (PricedGroup n) × (Fin (m+m) → UnitPoint) =>
      groupedTrainingList h z.1 z.2) := by
  have onLength (k : ℕ) : Dialogue.BorelFamily
      (fun z : (Fin k → PricedGroup n) × (Fin (m+m) → UnitPoint) =>
        groupedTrainingList h (List.ofFn z.1) z.2) := by
    cases k with
    | zero =>
      have eq : (fun z : (Fin 0 → PricedGroup n) × (Fin (m+m) → UnitPoint) =>
          groupedTrainingList h (List.ofFn z.1) z.2) = fun _ =>
          Dialogue.ret (ι := Fin n) (fun _ : Fin m => (⟨0,0,([],[])⟩ : IndexedSample n)) := by
        funext z
        simp [groupedTrainingList]
      rw [eq]
      exact Dialogue.BorelFamily.ret measurable_const
    | succ k =>
      let p : Fin (k+1) := ⟨0, Nat.zero_lt_succ k⟩
      let Input := (Fin (k+1) → PricedGroup n) × (Fin (m+m) → UnitPoint)
      let erased (a : Fin m → GroupedSample (k+1) n) := fun j => ((a j).1.val, (a j).2)
      have erasedMeas : Measurable erased := by
        apply measurable_pi_lambda
        intro j
        exact ((((measurable_of_finite Fin.val).comp measurable_fst).prodMk measurable_snd)).comp
          (measurable_pi_apply j)
      have after : Dialogue.BorelFamily (fun p : Input × (Fin m → GroupedSample (k+1) n) =>
          Dialogue.ret (ι := Fin n) (erased p.2)) :=
        Dialogue.BorelFamily.ret (erasedMeas.comp measurable_snd)
      have family := (borel_groupedTraining (m := m) h p).bind
        (f := fun _ out => Dialogue.ret (erased out)) after
      have eq : (fun z : Input => groupedTrainingList h (List.ofFn z.1) z.2) =
          (fun z : Input => (groupedTraining h p z.1 z.2).bind (fun out => .ret (erased out))) := by
        funext z
        exact groupedTrainingList_of_length h (List.ofFn z.1) List.length_ofFn z.1
          (fun j => (List.get_ofFn z.1 _).trans (congrArg z.1 (Fin.ext rfl)))
          (Nat.zero_lt_succ _) z.2
      rwa [eq]
  intro start count
  have measured : Measurable (fun x : List (PricedGroup n) × ((Fin (m+m) → UnitPoint) × Dialogue.AnswerTape) =>
      ((groupedTrainingList h x.1 x.2.1).replay x.2.2 start count).observation) := by
    apply measurable_from_list_prod
    intro k
    exact (onLength k start count).comp
      ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  exact measured.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))

theorem groupedTrainingList_checked (h : Fin n) (stock : List (PricedGroup n))
    (positive : 0 < stock.length) (seed : Fin (m+m) → UnitPoint) (v : Fin n → Valuation)
    (sound : ∀ g, Sound v (stock.get g)) (nonnegative : ∀ g, 0 ≤ total h (stock.get g)) :
    Dialogue.Checked v (fun output : Fin m → IndexedSample n =>
      ∀ j, ∃ group : Fin stock.length,
        (output j).1 = group.val ∧
        group = weightedTag (stockWeights h stock.get) ⟨0,positive⟩ (trainingPair seed j).1 ∧
        (output j).2.Correct v h (stock.get group) (trainingPair seed j).2)
      (m * (n+1)) (groupedTrainingList h stock seed) := by
  rw [groupedTrainingList, dif_pos positive]
  have checked := groupedTraining_checked v h ⟨0,positive⟩ stock.get sound nonnegative seed
  simpa only [Nat.add_zero] using checked.bind (n := 0)
    (p' := fun out : Fin m → IndexedSample n => ∀ j, ∃ g : Fin stock.length,
      (out j).1 = g.val ∧
      g = weightedTag (stockWeights h stock.get) ⟨0,positive⟩ (trainingPair seed j).1 ∧
      (out j).2.Correct v h (stock.get g) (trainingPair seed j).2) _
    (fun a cert => .ret (fun j => ⟨(a j).1, rfl, cert j⟩))

def drainReadTraining (stock : DrainStockChart n) (seed : DrainTrainingSeeds n m) :
    Dialogue (Fin n) (Fin n → Fin m → IndexedSample n) :=
  Dialogue.gather n (fun h => groupedTrainingList h (stock h) (seed h))

theorem borel_drainReadTraining :
    Dialogue.BorelFamily (fun z : DrainStockChart n × DrainTrainingSeeds n m =>
      drainReadTraining z.1 z.2) :=
  by
    apply borel_gather
    intro h
    have input : Measurable (fun z : DrainStockChart n × DrainTrainingSeeds n m => (z.1 h, z.2 h)) :=
      ((measurable_pi_apply h).comp measurable_fst).prodMk ((measurable_pi_apply h).comp measurable_snd)
    exact (borel_groupedTrainingList h).comp input

theorem drainReadTraining_checked (stock : DrainStockChart n) (seed : DrainTrainingSeeds n m)
    (v : Fin n → Valuation) (nonempty : ∀ h, 0 < (stock h).length)
    (sound : ∀ h g, Sound v ((stock h).get g)) (nonnegative : ∀ h g, 0 ≤ total h ((stock h).get g)) :
    Dialogue.Checked v (fun output : Fin n → Fin m → IndexedSample n =>
      ∀ h j, ∃ group : Fin (stock h).length, (output h j).1 = group.val ∧
        group = weightedTag (stockWeights h (stock h).get) ⟨0,nonempty h⟩ (trainingPair (seed h) j).1 ∧
        (output h j).2.Correct v h ((stock h).get group) (trainingPair (seed h) j).2)
      (n * (m * (n+1))) (drainReadTraining stock seed) :=
  Dialogue.gather_checked v n (m*(n+1)) _ _ (fun h =>
    groupedTrainingList_checked h (stock h) (nonempty h) (seed h) v (sound h) (nonnegative h))

end
end Cake.Cubic
