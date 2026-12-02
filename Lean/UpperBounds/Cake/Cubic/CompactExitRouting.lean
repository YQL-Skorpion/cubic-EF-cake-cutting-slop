import Cake.Cubic.CompactExitData
import Cake.Cubic.CompactCouponEqualizationHandoff
import Cake.Cubic.StageOpening

/-! The compact branch routes its recorded awards to one of three exits.
A large proposed buffer skips equalization. A zero margin finishes with
reference-equal bins. A positive small buffer is passed to the drain. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue Market MeasureTheory Set TranscriptMachine
open DrainTrialInput
open scoped Classical ENNReal BigOperators
noncomputable section

variable {n q : ℕ} [NeZero n]

local instance compactExitSideSpace : MeasurableSpace (Finset (Fin n)) := ⊤
local instance compactExitTags : MeasurableSpace (Finset ℕ) := ⊤
set_option synthInstance.maxSize 512

def compactExitDataOfCheckpoint (checkpoint : CompactCouponCheckpoint n q) : Option (CompactExitData n q) :=
  checkpoint.map (fun p => (p.1,⟨p.2.1.reverse,p.2.2⟩))

theorem measurable_compactExitDataOfCheckpoint : Measurable (compactExitDataOfCheckpoint (n := n) (q := q)) := by
  let X := CompactPreparedCoupons n q × (List (Fin n × CompactSelectedCoupon n) × List (PricedGroup n))
  have data : Measurable (fun p : X => (p.1,CompactCouponBatch.mk p.2.1.reverse p.2.2)) :=
    measurable_fst.prodMk (measurable_couponBatch_mk (measurable_list_reverse.comp measurable_snd.fst) measurable_snd.snd)
  exact (measurable_option_map_with (data.comp measurable_snd)).comp
    ((measurable_const (a := ())).prodMk measurable_id)

omit [NeZero n] in
theorem measurable_couponBatch_award (i : Fin n) : Measurable (fun b : CompactCouponBatch n => b.award i) := by
  have lookup : Measurable (fun b : CompactCouponBatch n => b.coupons[i.val]?) :=
    measurable_list_indexOption.comp (measurable_couponBatch_coupons.prodMk (measurable_const (a := i.val)))
  have segment : Measurable (SegmentedCoupon.taken : SegmentedCoupon n → PricedGroup n) :=
    measurable_list_append.comp ((measurable_list_append.comp (measurable_coupon_startSuffix.prodMk
      (measurable_list_flatten.comp measurable_coupon_whole))).prodMk measurable_coupon_lastPrefix)
  have taken : Measurable (fun a : Fin n × CompactSelectedCoupon n => a.2.segment.taken) :=
    segment.comp (measurable_compactSelected_segment.comp measurable_snd)
  exact (measurable_option_elim_with (taken.comp measurable_snd) (measurable_const (a := []))).comp
    ((measurable_const (a := ())).prodMk lookup)

theorem measurable_compactExitAwards : Measurable (compactExitAwards (n := n) (q := q)) := by
  apply measurable_pi_lambda
  intro i
  exact measurable_list_append.comp (((measurable_pi_apply i).comp (measurable_compactPrepared_before.comp measurable_fst)).prodMk
    ((measurable_couponBatch_award i).comp measurable_snd))

theorem measurable_compactExitScale : Measurable (compactExitScale (n := n) (q := q)) := by
  let Input := CompactExitData n q
  have s : Measurable (fun x : Input => x.1.scale) := measurable_compactPrepared_scale.comp measurable_fst
  have b : Measurable (fun x : Input => x.2.residue) := measurable_couponBatch_residue.comp measurable_snd
  exact measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp s).div ((measurable_pricedRowValue i).comp (s.prodMk b))

theorem measurable_compactExitGamma : Measurable (compactExitGamma (n := n) (q := q)) :=
  ((measurable_const.mul (measurable_const.mul (measurable_compactRecordedMargin.comp measurable_fst))).div_const _)

theorem measurableSet_compactExitLarge : MeasurableSet {x : CompactExitData n q | compactExitLarge x} :=
  measurableSet_le measurable_const measurable_compactExitGamma

theorem measurable_compactOpeningLarge : Measurable (compactOpeningLarge (n := n) (q := q)) :=
  measurable_compactExitAwards.prodMk (measurable_option_some.comp
    ((measurable_compactRecordedSide.comp measurable_fst).prodMk
      ((measurable_couponBatch_residue.comp measurable_snd).prodMk
        (measurable_compactExitScale.prodMk (measurable_compactRecordedMargin.comp measurable_fst)))))

theorem measurable_compactOpeningZero : Measurable (fun z : CompactExitData n q × TaggedReferenceBins (Fin n) n =>
    compactOpeningZero z.1 z.2) := by
  apply Measurable.prodMk _ measurable_const
  apply measurable_pi_lambda
  intro i
  exact measurable_list_append.comp (((measurable_pi_apply i).comp (measurable_compactExitAwards.comp measurable_fst)).prodMk
    (measurable_taggedCells.comp ((measurable_pi_apply i).comp measurable_snd)))

theorem measurable_compactOpeningRepaired : Measurable (fun z : CompactExitData n q × DrainOutput n =>
    compactOpeningRepaired z.1 z.2) := by
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro i
    exact measurable_list_append.comp (((measurable_pi_apply i).comp (measurable_compactExitAwards.comp measurable_fst)).prodMk
      ((measurable_pi_apply i).comp measurable_snd.fst))
  · exact measurable_option_some.comp
      ((measurable_compactRecordedSide.comp measurable_fst.fst).prodMk
        (measurable_snd.snd.prodMk ((measurable_compactExitScale.comp measurable_fst).prodMk
          (measurable_compactRecordedMargin.comp measurable_fst.fst))))

def compactExitEqualizationInput (ref : Fin n) (p : CompactExitData n q) : CompactFreshInput n :=
  CompactFreshInput.ofBatch p.2 ref p.1.scale (p.1.threshold ref) (compactExitGamma p)

theorem measurable_compactExitEqualizationInput (ref : Fin n) : Measurable (compactExitEqualizationInput (q := q) ref) :=
  ((measurable_couponBatch_parentFragments.comp measurable_snd).prodMk (measurable_couponBatch_residue.comp measurable_snd)).prodMk
    (measurable_const.prodMk (measurable_compactExitGamma.prodMk ((measurable_compactPrepared_scale.comp measurable_fst).prodMk
      ((measurable_pi_apply ref).comp (measurable_compactPrepared_threshold.comp measurable_fst)))))

private def exitEmpty (n : ℕ) : Allocation (Fin n) := fun _ => ∅

def compactExitEqualizationFamily (ref : Fin n) (cap : ℕ) : Family (Fin n) (CompactExitData n q) (CompactFreshState n cap) :=
  let E := (compactEqualizationFamily cap (fun _ => exitEmpty n) (exitEmpty n)).precomposeParams
    (compactExitEqualizationInput ref) (measurable_compactExitEqualizationInput ref)
  { E with
    action := fun z => if compactExitLarge z.1 then Instruction.finish else E.action z
    actionMeasurable := measurable_const.ite (measurable_fst measurableSet_compactExitLarge) E.actionMeasurable }

theorem compactExitEqualization_small (ref : Fin n) (cap : ℕ) (p : CompactExitData n q)
    (small : ¬ compactExitLarge p) : (compactExitEqualizationFamily ref cap).specialize p =
      compactFreshEqualizationMachine p.2 ref p.1.scale (p.1.threshold ref) (compactExitGamma p) cap
        (fun _ => exitEmpty n) (exitEmpty n) := by
  unfold compactExitEqualizationFamily
  apply Eq.trans ?_ (specialize_compactEqualizationFamily cap _ _ p.2 ref p.1.scale (p.1.threshold ref) (compactExitGamma p))
  apply TranscriptMachine.ext_fields <;> try rfl
  funext s
  exact if_neg small

def compactExitBalancedReadout (ref : Fin n) (cap : ℕ) (z : CompactExitData n q × CompactFreshState n cap) :
    CompactExitBalanced n q := (z.1, compactEqualizationResult cap (compactExitEqualizationInput ref z.1, z.2))

theorem measurable_compactExitBalancedReadout (ref : Fin n) (cap : ℕ) : Measurable (compactExitBalancedReadout (q := q) ref cap) :=
  measurable_fst.prodMk ((measurable_compactEqualizationResult cap).comp
    (((measurable_compactExitEqualizationInput ref).comp measurable_fst).prodMk measurable_snd))

def compactExitAccepted (d : CompactExitBalanced n q) : Prop := compactExitLarge d.1 ∨ d.2.isSome

theorem measurableSet_compactExitAccepted : MeasurableSet {d : CompactExitBalanced n q | compactExitAccepted d} :=
  (measurable_fst measurableSet_compactExitLarge).union
    ((measurable_option_isSome.comp measurable_snd) (measurableSet_singleton true))

def compactExitRepairInput (z : CompactExitBalanced n q) : CompactRepairInput n :=
  z.2.elim (fun _ => [], []) (fun result => (taggedBinsPhysical result.2, taggedCells result.1))

theorem measurable_compactExitRepairInput : Measurable (compactExitRepairInput (n := n) (q := q)) := by
  let Y := TaggedParentChart n × TaggedReferenceBins (Fin n) n
  have bins : Measurable (fun y : Y => taggedBinsPhysical y.2) := by
    apply measurable_pi_lambda
    intro (i : Fin n)
    exact measurable_taggedCells.comp ((measurable_pi_apply i).comp measurable_snd)
  have some : Measurable (fun result : TaggedParentChart n × TaggedReferenceBins (Fin n) n =>
      (taggedBinsPhysical result.2, taggedCells result.1)) :=
    bins.prodMk (measurable_taggedCells.comp measurable_fst)
  have out := (measurable_option_elim_with (some.comp measurable_snd) (measurable_const (a := ((fun _ => [],[]) : CompactRepairInput n)))).comp
    ((measurable_const (a := ())).prodMk (measurable_snd : Measurable (Prod.snd : CompactExitBalanced n q → _)))
  convert out using 1
  funext z
  rcases z with ⟨_,_ | _⟩ <;> rfl

def compactExitUsesRepair (z : CompactExitBalanced n q) : Prop :=
  ¬ compactExitLarge z.1 ∧ compactRecordedMargin z.1.1 ≠ 0 ∧ z.2.isSome

theorem measurableSet_compactExitUsesRepair : MeasurableSet {z : CompactExitBalanced n q | compactExitUsesRepair z} :=
  (measurable_fst measurableSet_compactExitLarge).compl.inter
    ((measurableSet_eq_fun (measurable_compactRecordedMargin.comp measurable_fst.fst) measurable_const).compl.inter
      ((measurable_option_isSome.comp measurable_snd) (measurableSet_singleton true)))

variable [NeZero (DrainParameters.blockCount n)]

def compactExitRepairFamily (C : ℕ) : Family (Fin n) (CompactExitBalanced n q) (CompactRepairState n C) :=
  let E := (compactRepairFamily C).precomposeParams compactExitRepairInput measurable_compactExitRepairInput
  { E with
    action := fun z => if compactExitUsesRepair z.1 then E.action z else Instruction.finish
    actionMeasurable := E.actionMeasurable.ite (measurable_fst measurableSet_compactExitUsesRepair) measurable_const }

theorem compactExitRepairFamily_active (C : ℕ) (d : CompactExitBalanced n q) (ready : compactExitUsesRepair d) :
    (compactExitRepairFamily C).specialize d = compactRepairRun C (compactExitRepairInput d) := by
  apply Eq.trans ?_ (compactRepairFamily_specialize C _)
  apply TranscriptMachine.ext_fields <;> try rfl
  funext s
  exact if_pos ready

def compactExitResultData (z : CompactExitBalanced n q × Option (DrainOutput n)) : Option (OpeningData n) :=
  if compactExitLarge z.1.1 then some (compactOpeningLarge z.1.1)
  else z.1.2.bind fun result =>
    if compactRecordedMargin z.1.1.1 = 0 then some (compactOpeningZero z.1.1 result.2)
    else z.2.map (compactOpeningRepaired z.1.1)

set_option maxHeartbeats 1200000 in
theorem measurable_compactExitResultData : Measurable (compactExitResultData (n := n) (q := q)) := by
  let X := CompactExitBalanced n q × Option (DrainOutput n)
  let Y := TaggedParentChart n × TaggedReferenceBins (Fin n) n
  let p : X → CompactExitData n q := fun z => z.1.1
  have pm : Measurable p := measurable_fst.fst
  have repaired : Measurable (fun z : X => z.2.map (compactOpeningRepaired (p z))) :=
    (measurable_option_map_with measurable_compactOpeningRepaired).comp (pm.prodMk measurable_snd)
  have go : Measurable (fun z : X × Y => if compactRecordedMargin (p z.1).1 = 0 then
      some (compactOpeningZero (p z.1) z.2.2) else z.1.2.map (compactOpeningRepaired (p z.1))) :=
    (measurable_option_some.comp (measurable_compactOpeningZero.comp ((pm.comp measurable_fst).prodMk measurable_snd.snd))).ite
      (measurableSet_eq_fun (measurable_compactRecordedMargin.comp (pm.comp measurable_fst).fst) measurable_const)
      (repaired.comp measurable_fst)
  have choice := (measurable_option_elim_with go (measurable_const (a := (none : Option (OpeningData n))))).comp
    (measurable_id.prodMk measurable_fst.snd)
  have branch : Measurable (fun z : X => z.1.2.bind fun result =>
    if compactRecordedMargin z.1.1.1 = 0 then some (compactOpeningZero z.1.1 result.2)
    else z.2.map (compactOpeningRepaired z.1.1)) := by
    convert choice using 1
    funext z
    rcases z with ⟨⟨_,_ | _⟩,_⟩ <;> rfl
  exact (measurable_option_some.comp (measurable_compactOpeningLarge.comp pm)).ite
    (pm measurableSet_compactExitLarge) branch

def compactExitResult (C : ℕ) (z : CompactExitBalanced n q × CompactRepairState n C) : Option (OpeningData n) :=
  compactExitResultData (z.1,(compactRepairOutput C (compactExitRepairInput z.1) z.2).2)

set_option maxHeartbeats 1200000 in
theorem measurable_compactExitResult (C : ℕ) : Measurable (compactExitResult (n := n) (q := q) C) := by
  let X := CompactExitBalanced n q × CompactRepairState n C
  have packet : Measurable (fun z : X => (compactExitRepairInput z.1,z.2)) :=
    (measurable_compactExitRepairInput.comp measurable_fst).prodMk measurable_snd
  have returned := ((measurable_compactRepairOutput C).comp packet).snd
  change Measurable (compactExitResultData ∘ (fun z : X => (z.1,(compactRepairOutput C (compactExitRepairInput z.1) z.2).2)))
  exact measurable_compactExitResultData.comp (measurable_fst.prodMk returned)

abbrev CompactExitRepairState (n q C : ℕ) := CompactExitBalanced n q × CompactRepairState n C
abbrev CompactExitState (n q cap C : ℕ) := CompactFreshState n cap ⊕ CompactExitRepairState n q C

def compactExitRepairStart (C : ℕ) (d : CompactExitBalanced n q) : CompactExitRepairState n q C :=
  (d,(compactExitRepairFamily C).start d)

theorem measurable_compactExitRepairStart (C : ℕ) : Measurable (compactExitRepairStart (n := n) (q := q) C) :=
  measurable_id.prodMk (compactExitRepairFamily C).startMeasurable

def compactExitRepairCarried (C : ℕ) : Family (Fin n) (CompactExitData n q) (CompactExitRepairState n q C) where
  start d := compactExitRepairStart C (d,none)
  startMeasurable := (measurable_compactExitRepairStart C).comp (measurable_id.prodMk measurable_const)
  action z := (compactExitRepairFamily C).action z.2
  actionMeasurable := (compactExitRepairFamily C).actionMeasurable.comp measurable_snd
  update z := (z.1.2.1,(compactExitRepairFamily C).update (z.1.2,z.2))
  updateMeasurable := measurable_fst.snd.fst.prodMk
    ((compactExitRepairFamily C).updateMeasurable.comp (measurable_fst.snd.prodMk measurable_snd))
  output _ := exitEmpty n

def compactExitHandoff (ref : Fin n) (cap C : ℕ) (z : CompactExitData n q × CompactFreshState n cap) :
    CompactExitRepairState n q C := compactExitRepairStart C (compactExitBalancedReadout ref cap z)

theorem measurable_compactExitHandoff (ref : Fin n) (cap C : ℕ) :
    Measurable (compactExitHandoff (q := q) ref cap C) :=
  (measurable_compactExitRepairStart C).comp (measurable_compactExitBalancedReadout ref cap)

def compactExitFamily (ref : Fin n) (cap C : ℕ) : Family (Fin n) (CompactExitData n q) (CompactExitState n q cap C) :=
  (compactExitEqualizationFamily ref cap).thenFamily (compactExitRepairCarried C)
    (compactExitHandoff ref cap C) (measurable_compactExitHandoff ref cap C)

def compactExitReadout (ref : Fin n) (cap C : ℕ) (z : CompactExitData n q × CompactExitState n q cap C) :
    Option (OpeningData n) :=
  compactExitResult C (z.2.elim (fun s => compactExitHandoff ref cap C (z.1,s)) id)

theorem measurable_compactExitReadout (ref : Fin n) (cap C : ℕ) :
    Measurable (compactExitReadout (q := q) ref cap C) := by
  let E := MeasurableEquiv.prodSumDistrib (CompactExitData n q) (CompactFreshState n cap) (CompactExitRepairState n q C)
  have done : Measurable (fun z : CompactExitData n q × CompactExitRepairState n q C => z.2) := measurable_snd
  have move := ((measurable_compactExitHandoff ref cap C).sumElim done).comp E.measurable
  apply (measurable_compactExitResult C).comp
  convert move using 1
  funext z
  rcases z with ⟨_,_ | _⟩ <;> rfl

end
end Cake.Cubic
