import Cake.Cubic.SeedMachine

/-! Group the first 2m uniform coordinates into independent seed pairs. -/

namespace Cake.Cubic.SeedMachine

open MeasureTheory
noncomputable section

def tapePairs (m : ℕ) (tape : RandomTape) (j : Fin m) : UnitPoint × UnitPoint :=
  (tape j.val, tape (m+j.val))

theorem measurable_tapePairs (m : ℕ) : Measurable (tapePairs m) :=
  measurable_pi_lambda _ fun j => (measurable_pi_apply j.val).prodMk (measurable_pi_apply (m+j.val))

theorem tapePairs_law (m : ℕ) :
    tapeLaw.map (tapePairs m) = Measure.pi (fun _ : Fin m => uniformUnit.prod uniformUnit) := by
  let W := UnitPoint
  let e : Fin m ⊕ Fin m ≃ Fin (m+m) := finSumFinEquiv
  let reindex := MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin m => W) e.symm
  let separate := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin m => W)
  let pair := MeasurableEquiv.arrowProdEquivProdArrow W W (Fin m)
  have indexLaw : (Measure.pi (fun _ : Fin (m+m) => uniformUnit)).map reindex =
      Measure.pi (fun _ : Fin m ⊕ Fin m => uniformUnit) :=
    Measure.pi_map_piCongrLeft e.symm (fun _ => uniformUnit)
  have separateLaw : (Measure.pi (fun _ : Fin m ⊕ Fin m => uniformUnit)).map separate =
      (Measure.pi (fun _ : Fin m => uniformUnit)).prod (Measure.pi (fun _ : Fin m => uniformUnit)) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin m => uniformUnit)).map_eq
  have pairLaw :
      ((Measure.pi (fun _ : Fin m => uniformUnit)).prod (Measure.pi (fun _ : Fin m => uniformUnit))).map
        pair.symm = Measure.pi (fun _ : Fin m => uniformUnit.prod uniformUnit) :=
    ((measurePreserving_arrowProdEquivProdArrow W W (Fin m) (fun _ => uniformUnit)
      (fun _ => uniformUnit)).symm pair).map_eq
  have get (f : Fin (m+m) → UnitPoint) (i : Fin m ⊕ Fin m) :
      reindex f i = f (e i) := by
    have applied := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ => W) f (e i)
    simpa only [Equiv.symm_apply_apply, reindex] using applied
  have factor : tapePairs m = (pair.symm ∘ separate ∘ reindex) ∘ tapePrefix (m+m) := by
    funext tape j
    change (tape j.val, tape (m+j.val)) =
      (reindex (tapePrefix (m+m) tape) (.inl j), reindex (tapePrefix (m+m) tape) (.inr j))
    rw [get, get]
    rfl
  rw [factor]
  simp only [Function.comp_assoc]
  rw [← Measure.map_map pair.symm.measurable (separate.measurable.comp
      (reindex.measurable.comp (measurable_tapePrefix _))),
    ← Measure.map_map separate.measurable (reindex.measurable.comp (measurable_tapePrefix _)),
    ← Measure.map_map reindex.measurable (measurable_tapePrefix _),
    tapePrefix_law, indexLaw, separateLaw, pairLaw]

end
end Cake.Cubic.SeedMachine
