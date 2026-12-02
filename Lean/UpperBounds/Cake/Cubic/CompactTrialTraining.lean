import Cake.Cubic.CompactTrialStocks
import Cake.Cubic.CompactTrialAwards
import Cake.Cubic.GroupedTraining
import Cake.Cubic.MarketPhysicalEpoch

/-! Sample in the original chart for every center, then perform the
actual finite retirement sequence on the eligible regular parents. -/

namespace Cake.Cubic

open NearCubic NearCubic.Dialogue NearCubic.Physical Market MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {k q m : ℕ} [NeZero k]

abbrev CompactSeeds (k m : ℕ) := Fin k → Fin (m + m) → UnitPoint
abbrev CompactSamples (k q m : ℕ) := Fin k → Fin m → GroupedSample q k

def compactReadTraining (H : ChartTable k (Fin q)) (fallback : Fin q) (seed : CompactSeeds k m) :
    Dialogue (Fin k) (CompactSamples k q m) :=
  Dialogue.gather k fun i => groupedTraining i fallback H.cells (seed i)

omit [NeZero k] in
theorem borel_compactReadTraining (H : ChartTable k (Fin q)) (fallback : Fin q) :
    BorelFamily (compactReadTraining (m := m) H fallback) :=
  borel_gather k _ fun i => (borel_groupedTraining i fallback).comp
    (measurable_const.prodMk (measurable_pi_apply i))

def compactTrainingTable (H : ChartTable k (Fin q)) (out : CompactSamples k q m) :
    TrainingFeatureTable (Fin k × Fin m) (Fin q) k where
  group a := (out a.1 a.2).1
  stock := H.cells
  left a := (out a.1 a.2).2.pieces.1
  right a := (out a.1 a.2).2.pieces.2
  mark a := (out a.1 a.2).2.point

def compactCenterSamples (i : Fin k) : Finset (Fin k × Fin m) :=
  Finset.univ.filter (fun p => p.1 = i)

theorem compactReadTraining_checked (H : ChartTable k (Fin q)) (fallback : Fin q) (seed : CompactSeeds k m)
    (v : Fin k → Valuation) (sound : ∀ g, Sound v (H.cells g)) :
    Dialogue.Checked v (fun out : CompactSamples k q m =>
        (∀ i a, (out i a).1 = weightedTag (stockWeights i H.cells) fallback (trainingPair (seed i) a).1 ∧
          (out i a).2.Correct v i (H.cells (out i a).1) (trainingPair (seed i) a).2) ∧
        (compactTrainingTable H out).Valid v)
      (k * (m * (k + 1))) (compactReadTraining H fallback seed) := by
  have h := Dialogue.gather_checked v k (m * (k + 1)) _ _
    (fun i => groupedTraining_checked v i fallback H.cells sound (H.cell_nonneg i) (seed i))
  apply Market.checked_imp h
  intro out valid
  exact ⟨valid, sound, fun a => (valid a.1 a.2).2.2.2⟩

structure CompactMenuRun (H : ChartTable k (Fin q)) (S : CompactStock H) (m rounds : ℕ) where
  samples : CompactSamples k q m
  result : Option ((compactTrainingTable H samples).CompactRun S.physicalScale compactCenterSamples
    (4 / (q : ℝ)) rounds (List.finRange k) S.eligibleParents)

def compactTrainingDialogue (H : ChartTable k (Fin q)) (S : CompactStock H) (fallback : Fin q)
    (rounds : ℕ) (seed : CompactSeeds k m) : Dialogue (Fin k) (CompactMenuRun H S m rounds) :=
  (compactReadTraining H fallback seed).bind fun out =>
    .ret ⟨out, (compactTrainingTable H out).tryCompactRun S.physicalScale compactCenterSamples
      (4 / (q : ℝ)) rounds (List.finRange k) S.eligibleParents⟩

theorem compactTrainingDialogue_checked (H : ChartTable k (Fin q)) (S : CompactStock H) (fallback : Fin q)
    (rounds : ℕ) (seed : CompactSeeds k m) (v : Fin k → Valuation) (sound : ∀ g, Sound v (H.cells g)) :
    Dialogue.Checked v (fun out : CompactMenuRun H S m rounds =>
      (compactTrainingTable H out.samples).Valid v ∧ ∃ R, out.result = some R)
      (k * (m * (k + 1))) (compactTrainingDialogue H S fallback rounds seed) := by
  unfold compactTrainingDialogue
  simpa only [Nat.add_zero] using (compactReadTraining_checked H fallback seed v sound).bind _ (n := 0)
    (p' := fun out : CompactMenuRun H S m rounds =>
      (compactTrainingTable H out.samples).Valid v ∧ ∃ R, out.result = some R)
    (fun out h => .ret ⟨h.2, (compactTrainingTable H out).tryCompactRun_success S.physicalScale
      compactCenterSamples (4 / (q : ℝ)) rounds (List.finRange k) S.eligibleParents
      h.2 (by positivity) (fun i => (S.physicalScale_pos i).le) S.eligible_cap⟩)

theorem compactTrainingDialogue_physical (H : ChartTable k (Fin q)) (S : CompactStock H) (fallback : Fin q)
    (rounds : ℕ) (seed : CompactSeeds k m) (v : Fin k → Valuation) (sound : ∀ g, Sound v (H.cells g)) :
    Dialogue.Checked v (fun out : CompactMenuRun H S m rounds =>
      ∃ R, out.result = some R ∧
        (∀ i, Sound v (TrainingFeatureTable.compactAwards R i)) ∧
        (∀ C ∈ TrainingFeatureTable.compactCleanup R, Sound v C ∧
          ∀ i, S.physicalScale i * total i C ≤ 4 / (q : ℝ)) ∧
        Sound v (TrainingFeatureTable.compactRetained R) ∧
        Supports (fun i j => S.physicalScale i * total i (TrainingFeatureTable.compactAwards R j))
          R.credits (fun i j => R.learnedMargin i j + R.crossGap i j) ∧
        ∀ (B : Type) [AddCommMonoid B] (w : Content B),
          (∑ i, w.cells (TrainingFeatureTable.compactAwards R i)) +
            w.cells (TrainingFeatureTable.compactCleanup R).flatten +
            w.cells (TrainingFeatureTable.compactRetained R) =
              ∑ g ∈ S.eligibleParents, w.cells (H.cells g))
      (k * (m * (k + 1))) (compactTrainingDialogue H S fallback rounds seed) := by
  apply Market.checked_imp (compactTrainingDialogue_checked H S fallback rounds seed v sound)
  rintro out ⟨valid, R, eq⟩
  refine ⟨R, eq, TrainingFeatureTable.compactAwards_sound valid R, ?_,
    TrainingFeatureTable.compactRetained_sound valid R, TrainingFeatureTable.compactAwards_support valid R,
    fun B _ w => TrainingFeatureTable.compactContent valid R w⟩
  intro C hc
  exact ⟨TrainingFeatureTable.compactCleanup_sound valid R hc, fun i =>
    TrainingFeatureTable.compactCleanup_cap valid R (fun j => (S.physicalScale_pos j).le) S.eligible_cap i hc⟩

theorem compact_training_rate {Cs : ℝ} (count : (m : ℝ) ≤ Cs * (k : ℝ)) :
    ((k * (m * (k + 1)) : ℕ) : ℝ) ≤ 2 * Cs * (k : ℝ) ^ 3 := by
  have one : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have nonneg : 0 ≤ Cs * (k : ℝ) := (Nat.cast_nonneg m).trans count
  push_cast
  calc
    (k : ℝ) * (m * (k + 1)) ≤ k * ((Cs * k) * (k + 1)) := by
      gcongr
    _ ≤ k * ((Cs * k) * (2 * k)) := by
      gcongr
      linarith
    _ = _ := by ring

end
end Cake.Cubic
