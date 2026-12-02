import Cake.Cubic.DrainTrialProbabilityBudget
import Cake.Cubic.DrainReserveBorel
import Cake.Cubic.SeedPairs

/-! The exact contiguous reserve tape block is reindexed by owner and
candidate and maps to the dependent finite start law. -/

namespace Cake.Cubic.DrainTrialInput

open MeasureTheory ProbabilityTheory NearCubic Set
open scoped ENNReal Classical
noncomputable section

variable {n r : ℕ} {A : Fin n → Type*} {D : DrainTrialInput n} {v : Fin n → Valuation}
  (V : D.Valid v) (S : D.SampleInput A) (sv : S.Valid (v := v))

def reserveSeedsOfTape (tape : RandomTape) : DrainReserve.ReserveSeeds n r :=
  fun h j => tape (finProdFinEquiv (h,j)).val

def reserveStartsOfTape (tape : RandomTape) : BlockStarts (survivorCount V S sv) r :=
  fun p => uniformTag (survivorCount V S sv p.1) (reserveSeedsOfTape tape p.1 p.2)

theorem measurable_reserveStartsOfTape : Measurable (reserveStartsOfTape (r := r) V S sv) :=
  measurable_pi_lambda _ fun p => (uniformTag_measurable (survivorCount V S sv p.1)).comp
    (measurable_pi_apply (finProdFinEquiv p).val)

theorem reserveStartsOfTape_law :
    tapeLaw.map (reserveStartsOfTape (r := r) V S sv) = candidateStartLaw (survivorCount V S sv) r := by
  let m := survivorCount V S sv
  let e : Fin n × Fin r ≃ Fin (n*r) := finProdFinEquiv
  let index (u : Fin (n*r) → UnitPoint) (p : Fin n × Fin r) := u (e p)
  let draw (u : Fin n × Fin r → UnitPoint) (p : Fin n × Fin r) := uniformTag (m p.1) (u p)
  have indexMeas : Measurable index := measurable_pi_lambda _ fun p => measurable_pi_apply (e p)
  have drawMeas : Measurable draw := measurable_pi_lambda _ fun p =>
    (uniformTag_measurable (m p.1)).comp (measurable_pi_apply p)
  change tapeLaw.map (draw ∘ index ∘ SeedMachine.tapePrefix (n*r)) = _
  rw [← Measure.map_map drawMeas (indexMeas.comp (SeedMachine.measurable_tapePrefix _)),
    ← Measure.map_map indexMeas (SeedMachine.measurable_tapePrefix _), SeedMachine.tapePrefix_law]
  have mapIndex : (Measure.pi (fun _ : Fin (n*r) => uniformUnit)).map index =
      Measure.pi (fun _ : Fin n × Fin r => uniformUnit) := by
    let reindex := MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin r => UnitPoint) e.symm
    have eq : index = reindex := by
      funext u p
      simpa only [Equiv.symm_apply_apply, reindex, index] using
        (MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ : Fin n × Fin r => UnitPoint) u (e p)).symm
    rw [eq]
    exact Measure.pi_map_piCongrLeft e.symm (fun _ => uniformUnit)
  rw [mapIndex]
  exact candidateStartLaw_from_uniform m r

theorem draws_eq_reserveStartsOfTape (tape : RandomTape) :
    DrainReserve.drawStarts (survivors V S sv)
      (fun h => by have := (survivor_count_and_value V S sv h).2.2.2; omega)
      (reserveSeedsOfTape (r := r) tape) =
      (fun h j => reserveStartsOfTape V S sv tape (h,j)) := rfl

variable [NeZero (DrainParameters.blockCount n)]

theorem default_candidate_gate_tape_failure (normalize : Fin n → ℝ) (nonnegative : ∀ j, 0 ≤ normalize j)
    (unit : D.u = DrainParameters.priceUnit n)
    (ratio : ∀ i, normalize i ≤ 2 * (n : ℝ) * D.scale i)
    (budget : ∀ i, (∑ h, ∑ g, orderedMass V S sv normalize i h g) ≤ 1)
    (training : ∀ h, (∑ g ∈ survivors V S sv h, scaledBad V S sv h g) ≤
      DrainParameters.badTolerance / (8 * (n : ℝ))) :
    tapeLaw {tape | ¬ (reserveAccept V S sv (fun h j => reserveStartsOfTape (r := DrainParameters.blockCount n) V S sv tape (h,j))
      normalize (DrainParameters.residueCap n) ∧
      ∀ h, (3 / 4 : ℝ) * DrainParameters.blockCount n ≤
        (goodTags V S sv (fun k j => reserveStartsOfTape (r := DrainParameters.blockCount n) V S sv tape (k,j))
          h DrainParameters.endpointTolerance).card)} ≤ ENNReal.ofReal (2 / 100) := by
  let r := DrainParameters.blockCount n
  let bad : Set (BlockStarts (survivorCount V S sv) r) := {σ |
    ¬ (reserveAccept V S sv (fun h j => σ (h, j)) normalize (DrainParameters.residueCap n) ∧
      ∀ h, (3 / 4 : ℝ) * DrainParameters.blockCount n ≤
        (goodTags V S sv (fun k j => σ (k,j)) h DrainParameters.endpointTolerance).card)}
  have bm : MeasurableSet bad := bad.toFinite.measurableSet
  change tapeLaw (reserveStartsOfTape V S sv ⁻¹' bad) ≤ _
  rw [← Measure.map_apply (measurable_reserveStartsOfTape V S sv) bm,
    reserveStartsOfTape_law V S sv]
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (default_candidate_gate_failure V S sv normalize nonnegative unit ratio budget training)

end

end Cake.Cubic.DrainTrialInput
