import Cake.Cubic.DrainTrialSetupBorel

/-! For a fixed entering market, the priced training responses are the
only changing inputs to the cleanup and coupon setup. -/

namespace Cake.Cubic.DrainTrialInput

open MeasureTheory NearCubic NearCubic.Physical Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {A : Fin n → Type*} {X : Type*} [MeasurableSpace X]

local instance setupFixedNatTags : MeasurableSpace (Finset ℕ) := ⊤
local instance setupFixedFinTags (m : ℕ) : MeasurableSpace (Finset (Fin m)) := ⊤

variable (D : DrainTrialInput n) [∀ h, Fintype (A h)] (S : X → D.SampleInput A)
  (sample : ∀ h, Finset (A h)) (draws : ∀ x h, (S x).draws h = sample h)
  (table : ∀ h, Measurable (fun x => (S x).table h))

set_option maxHeartbeats 850000 in
include table draws in
theorem measurable_beforeReserve_fixedInput : Measurable (fun x => D.pureBeforeReserve (S x)) := by
  let data (h : Fin n) (x : X) : TrainingFeatureTable (A h) (D.Index h) n × (Fin n → ℝ) :=
    ((S x).table h, D.scale)
  have dm (h : Fin n) : Measurable (data h) := (table h).prodMk measurable_const
  apply measurable_pureBeforeReserve (D := fun _ => D)
    measurable_const measurable_const measurable_const measurable_const measurable_const measurable_const
  · apply measurable_pi_lambda
    intro i
    apply measurable_list_flatten.comp
    apply (measurable_list_ofFn n).comp
    apply measurable_pi_lambda
    intro h
    simp only [draws]
    exact (TrainingFeatureTable.measurable_pureMenuChart (sample h) Finset.univ h i).comp
      ((table h).prodMk (measurable_const (a := D.scale)))
  · apply measurable_pi_lambda
    intro i
    unfold pureTrainingCredits
    apply Finset.measurable_sum
    intro h _
    let data (x : X) : TrainingFeatureTable (A h) (D.Index h) n × ((Fin n → ℝ) × ℝ) :=
      ((S x).table h, (D.scale,D.u))
    have dm : Measurable data := (table h).prodMk measurable_const
    have measured := (TrainingFeatureTable.measurable_pureCredits (A := A h) (G := D.Index h)
      (sample h) Finset.univ h i).comp dm
    have eq : (fun x => ((S x).table h).pureCredits ((S x).draws h) D.scale h D.u Finset.univ i) =
        (fun p => p.1.pureCredits (sample h) p.2.1 h p.2.2 Finset.univ i) ∘ data := by
      funext x
      rw [draws]
      rfl
    rwa [eq]
  · unfold pureTrainingCleanup
    apply measurable_list_flatten.comp
    apply (measurable_list_ofFn n).comp
    apply measurable_pi_lambda
    intro h
    have measured := (TrainingFeatureTable.measurable_pureMenuCleanup (A := A h) (G := D.Index h)
      (sample h) Finset.univ h).comp (dm h)
    have eq : (fun x => ((S x).table h).pureMenuCleanup ((S x).draws h) D.scale h Finset.univ) =
        (fun p => p.1.pureMenuCleanup (sample h) p.2 h Finset.univ) ∘ data h := by
      funext x
      rw [draws]
      rfl
    rwa [eq]
  · apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro h
    have measured := (TrainingFeatureTable.measurable_pureThreshold (A := A h) (G := D.Index h)
      (sample h) Finset.univ h i).comp (dm h)
    have eq : (fun x => D.pureTrainingThreshold (S x) i h) =
        (fun p => p.1.pureThreshold (sample h) p.2 h Finset.univ i) ∘ data h := by
      funext x
      unfold pureTrainingThreshold
      rw [draws]
      rfl
    rwa [eq]
  · apply measurable_pi_lambda
    intro h
    have mapped : Measurable (fun s : Finset (D.Index h) => s.image Fin.val) := measurable_of_finite _
    have measured := mapped.comp ((TrainingFeatureTable.measurable_pureRemaining (A := A h) (G := D.Index h)
      (sample h) Finset.univ h).comp (dm h))
    have eq : (fun x => (D.pureSurvivors (S x) h).image Fin.val) =
        fun x => ((data h x).1.pureRemaining (sample h) (data h x).2 h Finset.univ).image Fin.val := by
      funext x
      unfold pureSurvivors
      rw [draws]
    rw [eq]
    exact measured

end

end Cake.Cubic.DrainTrialInput
