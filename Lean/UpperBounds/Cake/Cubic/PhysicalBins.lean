import Cake.Cubic.ConcentrationTags
import Cake.Cubic.CertificateArcs

/-! Assign each entire priced residue fragment to a recorded bin without
additional queries. The physical assignment is the one analyzed by the
independent uniform bin law. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical MeasureTheory Set
open scoped BigOperators

noncomputable section

variable {n k m : ℕ}

def physicalBins (fragment : Fin m → List (Cell n)) (label : Fin m → Fin k)
    (bin : Fin k) : List (Cell n) :=
  (List.ofFn fun i => if label i = bin then fragment i else []).flatten

theorem physicalBins_content (fragment : Fin m → List (Cell n)) (label : Fin m → Fin k)
    (bin : Fin k) {A : Type*} [AddCommMonoid A] (w : Content A) :
    w.cells (physicalBins fragment label bin) = ∑ i, if label i = bin then w.cells (fragment i) else 0 := by
  rw [physicalBins, Content.cells_collect]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

theorem physicalBins_conserves (fragment : Fin m → List (Cell n)) (label : Fin m → Fin k)
    {A : Type*} [AddCommMonoid A] (w : Content A) :
    (∑ bin, w.cells (physicalBins fragment label bin)) = ∑ i, w.cells (fragment i) := by
  simp_rw [physicalBins_content]
  rw [Finset.sum_comm]
  simp

theorem physicalBins_sound {v : Fin n → Valuation} {fragment : Fin m → List (Cell n)}
    (sound : ∀ i, Sound v (fragment i)) (label : Fin m → Fin k) (bin : Fin k) :
    Sound v (physicalBins fragment label bin) := by
  intro cell member observer
  obtain ⟨stock, inList, inStock⟩ := List.mem_flatten.mp member
  obtain ⟨i, eq⟩ := List.mem_ofFn.mp inList
  subst stock
  by_cases hits : label i = bin
  · exact sound i cell (by simpa [hits] using inStock) observer
  · simp [hits] at inStock

theorem physicalBins_load {v : Fin n → Valuation} {fragment : Fin m → List (Cell n)}
    (sound : ∀ i, Sound v (fragment i)) (ref : Fin n) (label : Fin m → Fin k) (bin : Fin k) (width : ℝ) :
    total ref (physicalBins fragment label bin) / width =
      binLoad (fun i => total ref (fragment i) / width) bin label := by
  rw [← cells_actual (physicalBins_sound sound label bin), physicalBins_content, Finset.sum_div]
  unfold binLoad
  apply Finset.sum_congr rfl
  intro i _
  rw [cells_actual (sound i)]
  by_cases hits : label i = bin <;> simp [hits, binContribution]

def seedBins [NeZero k] (fragment : Fin m → List (Cell n)) (seeds : Fin m → UnitPoint) :
    Fin k → List (Cell n) := physicalBins fragment (fun i => uniformTag k (seeds i))

/-- The paper's joint reference-mass and bad-mass bound for the actual tape
implementation that forms the charts later used by the balancing routine. -/
theorem seedBins_failure_le_one_percent [NeZero k] {v : Fin n → Valuation}
    {fragment : Fin m → List (Cell n)} (sound : ∀ i, Sound v (fragment i)) (ref : Fin n)
    (width : ℝ) {q : ℝ} (hq : 0 < q) (qLarge : 655360 * (k : ℝ) ^ 2 ≤ q) (bad : Fin m → ℝ)
    (massBounds : ∀ i, total ref (fragment i) / width ∈ Icc 0 (4 / (3 * q)))
    (badBounds : ∀ i, bad i ∈ Icc 0 (4 / (3 * q)))
    (totalMass : ∑ i, total ref (fragment i) / width = 1) (totalBad : ∑ i, bad i ≤ 1 / 400) :
    (Measure.pi (fun _ : Fin m => uniformUnit)).real {seeds | ∃ j : Fin k,
      total ref (seedBins fragment seeds j) / width < (1 - 1 / 32) / (k : ℝ) ∨
      (1 + 1 / 32) / (k : ℝ) < total ref (seedBins fragment seeds j) / width ∨
      1 / (100 * (k : ℝ)) < binLoad bad j (fun i => uniformTag k (seeds i))} ≤ 1 / 100 := by
  let mass (i : Fin m) := total ref (fragment i) / width
  let event := {labels : Fin m → Fin k | ∃ j : Fin k,
    binLoad mass j labels < (1 - 1 / 32) / (k : ℝ) ∨
    (1 + 1 / 32) / (k : ℝ) < binLoad mass j labels ∨
    1 / (100 * (k : ℝ)) < binLoad bad j labels}
  let draw (seeds : Fin m → UnitPoint) (i : Fin m) := uniformTag k (seeds i)
  have measurableDraw : Measurable draw :=
    measurable_pi_lambda _ fun i => (uniformTag_measurable k).comp (measurable_pi_apply i)
  have measurableEvent : MeasurableSet event := (Set.to_countable event).measurableSet
  have law := bin_assignment_failure_le_one_percent hq qLarge mass bad massBounds badBounds totalMass totalBad
  change (binAssignmentLaw (Fin m) k).real event ≤ 1 / 100 at law
  rw [← uniformTag_product_law k, measureReal_def, Measure.map_apply measurableDraw measurableEvent] at law
  simpa [measureReal_def, draw, event, mass, seedBins, physicalBins_load sound] using law

end
end Cake.Cubic
