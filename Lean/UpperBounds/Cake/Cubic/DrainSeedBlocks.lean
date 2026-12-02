import Cake.Cubic.DrainCompleteDialogue
import Cake.Cubic.SeedPairs

/-! The full drain draws three independent finite uniform blocks. The
IDs in the reservation block are reshaped only after their independent
uniform coordinates have been revealed. -/

namespace Cake.Cubic

open MeasureTheory
noncomputable section

def cutSeedBlock (a b : ℕ) (u : Fin (a+b) → UnitPoint) :
    (Fin a → UnitPoint) × (Fin b → UnitPoint) :=
  (fun i => u (Fin.castAdd b i), fun j => u (Fin.natAdd a j))

theorem measurable_cutSeedBlock (a b : ℕ) : Measurable (cutSeedBlock a b) :=
  (measurable_pi_lambda _ fun _ => measurable_pi_apply _).prodMk
    (measurable_pi_lambda _ fun _ => measurable_pi_apply _)

theorem cutSeedBlock_law (a b : ℕ) :
    (Measure.pi (fun _ : Fin (a+b) => uniformUnit)).map (cutSeedBlock a b) =
      (Measure.pi (fun _ : Fin a => uniformUnit)).prod (Measure.pi (fun _ : Fin b => uniformUnit)) := by
  let e : Fin a ⊕ Fin b ≃ Fin (a+b) := finSumFinEquiv
  let reindex := MeasurableEquiv.piCongrLeft (fun _ : Fin a ⊕ Fin b => UnitPoint) e.symm
  let separate := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => UnitPoint)
  have get (u : Fin (a+b) → UnitPoint) (j : Fin a ⊕ Fin b) : reindex u j = u (e j) := by
    have applied := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ => UnitPoint) u (e j)
    simpa only [Equiv.symm_apply_apply, reindex] using applied
  have factor : cutSeedBlock a b = separate ∘ reindex := by
    funext u
    apply Prod.ext <;> funext j
    · change u (Fin.castAdd b j) = reindex u (.inl j)
      rw [get]
      rfl
    · change u (Fin.natAdd a j) = reindex u (.inr j)
      rw [get]
      rfl
  have reindexLaw : (Measure.pi (fun _ : Fin (a+b) => uniformUnit)).map reindex =
      Measure.pi (fun _ : Fin a ⊕ Fin b => uniformUnit) :=
    Measure.pi_map_piCongrLeft e.symm (fun _ => uniformUnit)
  rw [factor, ← Measure.map_map separate.measurable reindex.measurable, reindexLaw]
  exact (measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => uniformUnit)).map_eq

def cutThreeSeedBlocks (a b c : ℕ) (u : Fin (a+(b+c)) → UnitPoint) :
    (Fin a → UnitPoint) × ((Fin b → UnitPoint) × (Fin c → UnitPoint)) :=
  Prod.map id (cutSeedBlock b c) (cutSeedBlock a (b+c) u)

theorem measurable_cutThreeSeedBlocks (a b c : ℕ) : Measurable (cutThreeSeedBlocks a b c) :=
  (measurable_id.prodMap (measurable_cutSeedBlock b c)).comp (measurable_cutSeedBlock a (b+c))

theorem cutThreeSeedBlocks_law (a b c : ℕ) :
    (Measure.pi (fun _ : Fin (a+(b+c)) => uniformUnit)).map (cutThreeSeedBlocks a b c) =
      (Measure.pi (fun _ : Fin a => uniformUnit)).prod
        ((Measure.pi (fun _ : Fin b => uniformUnit)).prod (Measure.pi (fun _ : Fin c => uniformUnit))) := by
  change (Measure.pi (fun _ : Fin (a+(b+c)) => uniformUnit)).map
    (Prod.map id (cutSeedBlock b c) ∘ cutSeedBlock a (b+c)) = _
  rw [← Measure.map_map (measurable_id.prodMap (measurable_cutSeedBlock b c)) (measurable_cutSeedBlock a (b+c)),
    cutSeedBlock_law, ← Measure.map_prod_map _ _ measurable_id (measurable_cutSeedBlock b c),
    Measure.map_id, cutSeedBlock_law]

theorem tape_cutThreeSeedBlocks_law (a b c : ℕ) :
    tapeLaw.map (cutThreeSeedBlocks a b c ∘ SeedMachine.tapePrefix (a+(b+c))) =
      (Measure.pi (fun _ : Fin a => uniformUnit)).prod
        ((Measure.pi (fun _ : Fin b => uniformUnit)).prod (Measure.pi (fun _ : Fin c => uniformUnit))) := by
  rw [← Measure.map_map (measurable_cutThreeSeedBlocks a b c) (SeedMachine.measurable_tapePrefix _),
    SeedMachine.tapePrefix_law, cutThreeSeedBlocks_law]

namespace DrainTrialInput

theorem splitDrainSeeds_eq_flat (n t r m : ℕ) (u : Fin (n*(t+t)+(n*r+(n*m+n*m))) → UnitPoint) :
    splitDrainSeeds n t r m u =
      let seed := cutThreeSeedBlocks (n*(t+t)) (n*r) (n*m+n*m) u
      (seed.1, (fun h j => seed.2.1 (finProdFinEquiv (h,j)), seed.2.2)) := rfl

end DrainTrialInput
end
end Cake.Cubic
