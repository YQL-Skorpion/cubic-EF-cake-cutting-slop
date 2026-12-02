import Cake.Cubic.CompactTrialTaggedArcMeasurable
import Cake.Cubic.CompactTrialTaggedEqualizer

/-! Borel replay of compact's adaptive tagged reference equalizer. The
donor and recipient are chosen from the actual cached bin values. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set
open scoped Classical
noncomputable section

variable {I : Type} {k cap : ℕ}

theorem measurable_indexed_lookup {J X : Type*} [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]
    [MeasurableSpace X] : Measurable (fun p : J × (J → X) => p.2 p.1) :=
  measurable_from_prod_countable_right (fun j => measurable_pi_apply j)

private theorem measurable_list_findIndexOption {P J : Type*} [MeasurableSpace P] [MeasurableSpace J]
    {passes : P → J → Bool} (meas : ∀ j, Measurable (fun p => passes p j)) (order : List J) :
    Measurable (fun p => order.find? (passes p)) := by
  induction order with
  | nil => exact measurable_const
  | cons j rest ih =>
    have test : MeasurableSet {p : P | passes p j = true} := measurableSet_eq_fun (meas j) measurable_const
    have both := @Measurable.ite _ _ _ _ _ _ (fun p : P => passes p j = true)
      (fun _ => inferInstance) test (measurable_const (a := some j)) ih
    convert both using 1
    funext p
    by_cases h : passes p j = true
    · simp [h]
    · have no : passes p j = false := Bool.eq_false_of_not_eq_true h
      simp [no]

theorem measurable_referencePair [MeasurableSpace I] (order : List I) :
    Measurable (fun p : (I → ℝ) × (I → ℝ) => referencePair order p.1 p.2) := by
  let Input := (I → ℝ) × (I → ℝ)
  have surplus (i : I) : Measurable (fun p : Input => decide (p.2 i < p.1 i)) := by
    apply measurable_to_bool
    simpa only [preimage, mem_singleton_iff, decide_eq_true_eq, Function.comp_def] using
      measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) ((measurable_pi_apply i).comp measurable_fst)
  have deficit (i : I) : Measurable (fun p : Input => decide (p.1 i < p.2 i)) := by
    apply measurable_to_bool
    simpa only [preimage, mem_singleton_iff, decide_eq_true_eq, Function.comp_def] using
      measurableSet_lt ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)
  have getD := measurable_list_findIndexOption surplus order
  have getR := measurable_list_findIndexOption deficit order
  have found : Measurable (fun p : Input × I =>
      (order.find? fun i => decide (p.1.1 i < p.1.2 i)).map (fun j => (p.2,j))) :=
    (measurable_option_map_with (measurable_id : Measurable (id : I × I → I × I))).comp
      (measurable_snd.prodMk (getR.comp measurable_fst))
  have both := (measurable_option_elim_with found (measurable_const (a := (none : Option (I × I))))).comp
    (measurable_id.prodMk getD)
  convert both using 1
  funext p
  simp only [Function.comp_apply, id_eq, referencePair]
  cases (order.find? (fun i => decide (p.2 i < p.1 i))) <;> rfl

theorem measurable_commitTaggedArc_fixed (donor recipient : I) :
    Measurable (fun p : TaggedReferenceBins I k × TaggedArcResult k => commitTaggedArc p.1 donor recipient p.2) := by
  apply measurable_pi_lambda
  intro i
  let Input := TaggedReferenceBins I k × TaggedArcResult k
  have before : Measurable (fun p : Input => p.1 i) := (measurable_pi_apply i).comp measurable_fst
  have rest : Measurable (fun p : Input => p.2.second.right) :=
    measurable_taggedSplit_right.comp (measurable_taggedArc_second.comp measurable_snd)
  have award : Measurable (fun p : Input => p.2.second.left) :=
    measurable_taggedSplit_left.comp (measurable_taggedArc_second.comp measurable_snd)
  by_cases don : i = donor
  · simpa only [commitTaggedArc, if_pos don] using rest
  · by_cases rec : i = recipient
    · simpa only [commitTaggedArc, if_neg don, if_pos rec, Function.comp_def] using
        measurable_list_append.comp (before.prodMk award)
    · simpa only [commitTaggedArc, if_neg don, if_neg rec] using before

theorem measurable_commitTaggedArc [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I] :
    Measurable (fun p : (I × I) × (TaggedReferenceBins I k × TaggedArcResult k) =>
      commitTaggedArc p.2.1 p.1.1 p.1.2 p.2.2) :=
  measurable_from_prod_countable_right (fun p => measurable_commitTaggedArc_fixed p.1 p.2)

abbrev TaggedBalanceInput (I : Type) (k fuel cap : ℕ) :=
  ((Fin k → ℝ) × (Fin k → ℝ)) × ((I → ℝ) × (TaggedReferenceBins I k × (Fin fuel → Fin cap → UnitPoint)))

theorem borel_balanceTaggedReference [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (ref : Fin k) (order : List I) (fuel : ℕ) :
    BorelFamily (fun p : TaggedBalanceInput I k fuel cap =>
      balanceTaggedReference ref p.1.1 p.1.2 order p.2.1 fuel p.2.2.2 p.2.2.1) := by
  induction fuel with
  | zero => exact BorelFamily.ret (measurable_option_some.comp measurable_snd.snd.fst)
  | succ fuel ih =>
    let Input := TaggedBalanceInput I k (fuel+1) cap
    let Branch := Input × (I × I)
    let bins (p : Input) := p.2.2.1
    let values (p : Input) (j : I) := total ref (taggedCells (bins p j))
    have mbins : Measurable bins := measurable_snd.snd.fst
    have masses : Measurable values := measurable_pi_lambda _ fun j => (measurable_chart_total ref).comp
      (measurable_taggedCells.comp ((measurable_pi_apply j).comp mbins))
    have pair := (measurable_referencePair order).comp (masses.prodMk measurable_snd.fst)
    have returnBins : BorelFamily (fun p : Input => Dialogue.ret (ι := Fin k) (some (bins p))) :=
      BorelFamily.ret (measurable_option_some.comp mbins)
    have donor : Measurable (fun p : Branch => bins p.1 p.2.1) :=
      measurable_indexed_lookup.comp (measurable_snd.fst.prodMk (mbins.comp measurable_fst))
    have take (pick : Branch → I) (hm : Measurable pick) : Measurable (fun p : Branch => p.1.2.1 (pick p)) :=
      measurable_indexed_lookup.comp (hm.prodMk measurable_fst.snd.fst)
    have massAt (pick : Branch → I) (hm : Measurable pick) : Measurable (fun p : Branch => values p.1 (pick p)) :=
      measurable_indexed_lookup.comp (hm.prodMk (masses.comp measurable_fst))
    have amount : Measurable (fun p : Branch => referenceAmount ref p.1.2.1 (taggedBinsPhysical (bins p.1)) p.2.1 p.2.2) :=
      ((massAt (fun p => p.2.1) measurable_snd.fst).sub
        (take (fun p => p.2.1) measurable_snd.fst)).min
        ((take (fun p => p.2.2) measurable_snd.snd).sub (massAt (fun p => p.2.2) measurable_snd.snd))
    have seedList : Measurable (fun p : Branch => List.ofFn (p.1.2.2.2 0)) :=
      (measurable_list_ofFn cap).comp ((measurable_pi_apply _).comp measurable_fst.snd.snd.snd)
    have attempt : BorelFamily (fun p : Branch => taggedRetriedArc ref p.1.1.1 p.1.1.2
        (referenceAmount ref p.1.2.1 (taggedBinsPhysical (bins p.1)) p.2.1 p.2.2) (bins p.1 p.2.1)
        (List.ofFn (p.1.2.2.2 0))) :=
      (borel_taggedRetriedArc ref).comp ((donor.prodMk (measurable_fst.fst.prodMk amount)).prodMk seedList)
    let Found := Branch × (UnitPoint × TaggedArcResult k)
    have changed : Measurable (fun p : Found => commitTaggedArc (bins p.1.1) p.1.2.1 p.1.2.2 p.2.2) :=
      measurable_commitTaggedArc.comp (measurable_fst.snd.prodMk ((mbins.comp measurable_fst.fst).prodMk measurable_snd.snd))
    have skipSeeds : Measurable (fun p : Found => fun j : Fin fuel => p.1.1.2.2.2 j.succ) :=
      measurable_pi_lambda _ fun j => (measurable_pi_apply j.succ).comp measurable_fst.fst.snd.snd.snd
    let nextD (p : Found) := balanceTaggedReference ref p.1.1.1.1 p.1.1.1.2 order p.1.1.2.1 fuel
        (fun j => p.1.1.2.2.2 j.succ) (commitTaggedArc (bins p.1.1) p.1.2.1 p.1.2.2 p.2.2)
    have next : BorelFamily nextD :=
      ih.comp (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.fst.prodMk (changed.prodMk skipSeeds)))
    have failed : BorelFamily (fun _ : Branch => Dialogue.ret (ι := Fin k) (none : Option (TaggedReferenceBins I k))) :=
      BorelFamily.ret measurable_const
    have after := attempt.bind (f := fun p out => out.elim (.ret none) (fun accepted => nextD (p,accepted)))
      (borel_option_cases next failed)
    have both := (borel_option_cases after returnBins).comp (measurable_id.prodMk pair)
    convert both using 1
    funext p
    simp only [balanceTaggedReference, Function.comp_apply, id_eq, values, taggedBinsPhysical, bins]
    cases referencePair order (fun j => total ref (taggedCells (p.2.2.1 j))) p.2.1 with
    | none => rfl
    | some b =>
      simp only [Option.elim_some]
      congr 1
      funext out
      cases out <;> rfl

private def taggedBufferCoordinates (out : TaggedBufferSplit k) : TaggedParentChart k × TaggedParentChart k :=
  (out.buffer,out.kept)

instance : MeasurableSpace (TaggedBufferSplit k) := MeasurableSpace.comap taggedBufferCoordinates inferInstance

theorem measurable_taggedBuffer_buffer : Measurable (TaggedBufferSplit.buffer : TaggedBufferSplit k → _) :=
  measurable_fst.comp (comap_measurable taggedBufferCoordinates)

theorem measurable_taggedBuffer_kept : Measurable (TaggedBufferSplit.kept : TaggedBufferSplit k → _) :=
  measurable_snd.comp (comap_measurable taggedBufferCoordinates)

theorem measurable_taggedBuffer_mk {P : Type*} [MeasurableSpace P] {buffer kept : P → TaggedParentChart k}
    (hb : Measurable buffer) (hk : Measurable kept) : Measurable (fun p => TaggedBufferSplit.mk (buffer p) (kept p)) :=
  measurable_comap_iff.mpr (hb.prodMk hk)

theorem borel_taggedOptionalBuffer (ref : Fin k) :
    BorelFamily (fun p : TaggedArcData k × List UnitPoint =>
      taggedOptionalBuffer ref p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.1.1 p.2) := by
  let Input := TaggedArcData k × List UnitPoint
  have discard : BorelFamily (fun p : Input => Dialogue.ret (ι := Fin k) (some (TaggedBufferSplit.mk [] p.1.1))) :=
    BorelFamily.ret (measurable_option_some.comp (measurable_taggedBuffer_mk measurable_const measurable_fst.fst))
  have second : Measurable (fun p : Unit × (UnitPoint × TaggedArcResult k) => p.2.2.second) :=
    measurable_taggedArc_second.comp measurable_snd.snd
  have done : BorelFamily (fun p : Input × Option (UnitPoint × TaggedArcResult k) =>
      Dialogue.ret (ι := Fin k) (p.2.map fun q => TaggedBufferSplit.mk q.2.second.left q.2.second.right)) :=
    BorelFamily.ret ((measurable_option_map_with (measurable_taggedBuffer_mk
      (measurable_taggedSplit_left.comp second) (measurable_taggedSplit_right.comp second))).comp
        ((measurable_const (a := ())).prodMk measurable_snd))
  have paid := (borel_taggedRetriedArc ref).bind
    (f := fun _ out => Dialogue.ret (out.map fun q => TaggedBufferSplit.mk q.2.second.left q.2.second.right)) done
  exact BorelFamily.ite (S := {p : Input | p.1.2.2 = 0})
    (measurableSet_eq_fun measurable_fst.snd.snd measurable_const) discard paid

theorem measurable_removeTaggedBuffer (first : I) :
    Measurable (fun p : TaggedReferenceBins I k × TaggedBufferSplit k => removeTaggedBuffer p.1 first p.2) := by
  apply measurable_pi_lambda
  intro j
  by_cases eq : j = first
  · subst j
    simpa only [removeTaggedBuffer, Function.update_self, Function.comp_def] using
      measurable_taggedBuffer_kept.comp (measurable_snd : Measurable (Prod.snd : TaggedReferenceBins I k × TaggedBufferSplit k → _))
  · simpa only [removeTaggedBuffer, Function.update_of_ne eq, Function.comp_def] using
      (measurable_pi_apply j).comp (measurable_fst : Measurable (Prod.fst : TaggedReferenceBins I k × TaggedBufferSplit k → _))

abbrev TaggedCompactEqualizerInput (I : Type) [Fintype I] (k cap : ℕ) :=
  ((Fin k → ℝ) × (Fin k → ℝ)) × ((I → ℝ) × (ℝ × (TaggedReferenceBins I k ×
    ((Fin cap → UnitPoint) × (Fin (Fintype.card I - 1) → Fin cap → UnitPoint)))))

theorem borel_taggedCompactEqualizer [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (ref : Fin k) (first : I) (order : List I) :
    BorelFamily (fun p : TaggedCompactEqualizerInput I k cap => taggedCompactEqualizer ref p.1.1 p.1.2
      first order p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  let Input := TaggedCompactEqualizerInput I k cap
  have bins : Measurable (fun p : Input => p.2.2.2.1) := measurable_snd.snd.snd.fst
  have proposal : BorelFamily (fun p : Input => taggedOptionalBuffer ref p.1.1 p.1.2 p.2.2.1
      (p.2.2.2.1 first) (List.ofFn p.2.2.2.2.1)) :=
    (borel_taggedOptionalBuffer ref).comp ((((measurable_pi_apply first).comp bins).prodMk
      (measurable_fst.prodMk measurable_snd.snd.fst)).prodMk
      ((measurable_list_ofFn cap).comp measurable_snd.snd.snd.snd.fst))
  let Update := Input × TaggedBufferSplit k
  have modified : Measurable (fun p : Update => removeTaggedBuffer p.1.2.2.2.1 first p.2) :=
    (measurable_removeTaggedBuffer first).comp ((bins.comp measurable_fst).prodMk measurable_snd)
  have go : BorelFamily (fun p : Update => balanceTaggedReference ref p.1.1.1 p.1.1.2 order p.1.2.1
      (Fintype.card I - 1) p.1.2.2.2.2.2 (removeTaggedBuffer p.1.2.2.2.1 first p.2)) :=
    (borel_balanceTaggedReference ref order (Fintype.card I - 1)).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk (modified.prodMk measurable_fst.snd.snd.snd.snd.snd)))
  have buffer : Measurable (fun p : Update × Option (TaggedReferenceBins I k) => p.1.2.buffer) :=
    measurable_taggedBuffer_buffer.comp measurable_fst.snd
  have done : BorelFamily (fun p : Update × Option (TaggedReferenceBins I k) =>
      Dialogue.ret (ι := Fin k) (p.2.map (fun final => (p.1.2.buffer,final)))) :=
    BorelFamily.ret ((measurable_option_map_with measurable_id).comp (buffer.prodMk measurable_snd))
  let nextD (p : Update) := (balanceTaggedReference ref p.1.1.1 p.1.1.2 order p.1.2.1
      (Fintype.card I - 1) p.1.2.2.2.2.2 (removeTaggedBuffer p.1.2.2.2.1 first p.2)).bind fun out =>
        Dialogue.ret (out.map fun final => (p.2.buffer,final))
  have next : BorelFamily nextD := go.bind (f := fun p out => Dialogue.ret (out.map fun final => (p.2.buffer,final))) done
  have none : BorelFamily (fun _ : Input => Dialogue.ret (ι := Fin k)
      (none : Option (TaggedParentChart k × TaggedReferenceBins I k))) := BorelFamily.ret measurable_const
  have both := proposal.bind (f := fun p out => out.elim (.ret Option.none) (fun hit => nextD (p,hit)))
    (borel_option_cases next none)
  convert both using 1
  funext p
  unfold taggedCompactEqualizer
  congr 1
  funext out
  cases out <;> rfl

end
end Cake.Cubic
