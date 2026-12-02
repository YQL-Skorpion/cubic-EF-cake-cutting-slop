import Cake.Cubic.CompactTrainingSequence
import Cake.Cubic.MeasuredMachineRetry

/-! Staged compact training with a measurable bank and market context.
Specialization recovers the exact fixed-stock sequential machine. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory TranscriptMachine
open scoped Classical
noncomputable section

variable {n q m : ℕ} {X : Type*} [MeasurableSpace X]

section MeasurableOffers

local instance familySpace (A : Type*) : MeasurableSpace (Finset A) := ⊤
local instance familySetSingleton (A : Type*) : MeasurableSingletonClass (Finset A) := ⟨fun _ => trivial⟩

theorem measurable_compactNextEligible_joint {stock : X → Stock q n} {scale : X → Fin n → ℝ}
    {live : X → Finset (Fin q)} {out : X → Fin m → GroupedSample q n}
    (stockM : Measurable stock) (scaleM : Measurable scale) (liveM : Measurable live) (outM : Measurable out)
    (h : Fin n) (rounds : ℕ) : Measurable (fun x => compactNextEligible (stock x) (scale x) h rounds (live x) (out x)) := by
  let T (x : X) := groupedFeatureTable (stock x) (out x)
  have mt : Measurable T := measurable_groupedFeatureTable.comp (stockM.prodMk outM)
  have offers : Measurable (fun p : Finset (Fin q) × TrainingFeatureTable (Fin m) (Fin q) n =>
      p.2.compactLocalOffers Finset.univ p.1) := by
    apply measurable_from_prod_countable_right
    intro alive
    apply measurable_pi_lambda
    intro g
    by_cases hg : g ∈ alive
    · simp only [TrainingFeatureTable.compactLocalOffers,hg,if_true]
      exact (measurable_pi_apply g).comp (TrainingFeatureTable.measurable_offers Finset.univ true)
    · simp only [TrainingFeatureTable.compactLocalOffers,hg,if_false]
      exact measurable_const
  have vals := TrainingFeatureTable.measurable_featureValues.comp (mt.prodMk scaleM)
  exact DrainMenuSnapshot.measurable_iterateRemaining (offers.comp (liveM.prodMk mt)) vals h (rounds+1) liveM

end MeasurableOffers

variable (stock : X → Stock q n) (stockM : Measurable stock) (blank : Stock q n)
  (fallback : Fin q) (scale : X → Fin n → ℝ) (scaleM : Measurable scale) (rounds : ℕ)
  (initial : X → CompactTrainingLedger n q m) (initialM : Measurable initial)

def compactCenterFamily (h : Fin n) : Family (Fin n) X (CompactTrainingStage n q m) :=
  let F := Family.seeded (borel_groupedTraining h fallback) stock stockM blank (fun _ _ => ∅) (fun _ => ∅)
  { start := fun x => (initial x,F.start x)
    startMeasurable := initialM.prodMk F.startMeasurable
    action := fun p => F.action (p.1,p.2.2)
    actionMeasurable := F.actionMeasurable.comp (measurable_fst.prodMk measurable_snd.snd)
    update := fun p => (p.1.2.1,F.update ((p.1.1,p.1.2.2),p.2))
    updateMeasurable := measurable_fst.snd.fst.prodMk
      (F.updateMeasurable.comp ((measurable_fst.fst.prodMk measurable_fst.snd.snd).prodMk measurable_snd))
    output := fun _ _ => ∅ }

def completeCompactCenterFamily (h : Fin n) (p : X × CompactTrainingStage n q m) : CompactTrainingLedger n q m :=
  completeCompactCenter (stock p.1) fallback h rounds (scale p.1) p.2

set_option maxHeartbeats 1700000 in
include stockM scaleM in
theorem measurable_completeCompactCenterFamily (h : Fin n) :
    Measurable (completeCompactCenterFamily (m := m) stock fallback scale rounds h) := by
  let out (p : X × CompactTrainingStage n q m) := readCompactCenter (stock p.1) fallback h p.2
  have sample : Measurable out := (Family.measurable_seededReadout stockM (borel_groupedTraining h fallback)
    (fun _ => ⟨fallback,0,([],[])⟩)).comp (measurable_fst.prodMk measurable_snd.snd)
  have liveStd : Measurable (fun p : X × CompactTrainingStage n q m => p.2.1.1) := measurable_snd.fst.fst
  have live' : @Measurable (X × CompactTrainingStage n q m) (Finset (Fin q)) _ ⊤ (fun p => p.2.1.1) :=
    fun s _ => liveStd (s.to_countable.measurableSet)
  have update := measurable_compactNextEligible_joint (stockM.comp measurable_fst) (scaleM.comp measurable_fst)
    live' sample h rounds
  have updateStd : Measurable (fun p : X × CompactTrainingStage n q m =>
      compactNextEligible (stock p.1) (scale p.1) h rounds p.2.1.1 (out p)) := fun s _ => update (t := s) trivial
  have tag : Measurable (fun p : X × CompactTrainingStage n q m => (h,p.2.1.1,out p)) :=
    measurable_const.prodMk (liveStd.prodMk sample)
  exact updateStd.prodMk (measurable_list_cons.comp (tag.prodMk measurable_snd.fst.snd))

include stockM initialM in
theorem compactCenterFamily_specialize (h : Fin n) (x : X) :
    (compactCenterFamily stock stockM blank fallback initial initialM h).specialize x =
      carryCompactCenter (stock x) fallback h (initial x) := by
  let wrap (M : TranscriptMachine (Fin n) (SeededState (m+m) (Stock q n))) :
      TranscriptMachine (Fin n) (CompactTrainingStage n q m) :=
    { initial := (initial x,M.initial)
      instruction := fun s => M.instruction s.2
      instructionMeasurable := M.instructionMeasurable.comp measurable_snd
      receive := fun p => (p.1.1,M.receive (p.1.2,p.2))
      receiveMeasurable := measurable_fst.fst.prodMk (M.receiveMeasurable.comp (measurable_fst.snd.prodMk measurable_snd))
      allocation := fun _ _ => ∅ }
  exact congrArg wrap (Family.seeded_specialize (borel_groupedTraining (m := m) h fallback)
    stock stockM blank (fun _ _ => ∅) (fun _ => ∅) x)

def compactTrainingFamily : (cs : List (Fin n)) → Family (Fin n) X (CompactSequenceState n q m cs)
  | [] => Family.fromMachine (compactTrainingSequence blank fallback (fun _ => 0) rounds [] (∅,[])) initial initialM
  | h::cs => (compactCenterFamily stock stockM blank fallback initial initialM h).thenFamily
      (compactTrainingFamily cs) (compactSequenceInitial blank fallback cs ∘ completeCompactCenterFamily stock fallback scale rounds h)
      ((measurable_compactSequenceInitial blank fallback cs).comp
        (measurable_completeCompactCenterFamily stock stockM fallback scale scaleM rounds h))

set_option maxHeartbeats 1700000 in
include stockM scaleM initialM in
theorem compactTrainingFamily_specialize (cs : List (Fin n)) (x : X) :
    (compactTrainingFamily stock stockM blank fallback scale scaleM rounds initial initialM cs).specialize x =
      compactTrainingSequence (stock x) fallback (scale x) rounds cs (initial x) := by
  induction cs with
  | nil => rfl
  | cons h cs ih =>
    let left := compactCenterFamily stock stockM blank fallback initial initialM h
    let right := compactTrainingFamily stock stockM blank fallback scale scaleM rounds initial initialM cs
    let step := compactSequenceInitial (m := m) blank fallback cs ∘ completeCompactCenterFamily stock fallback scale rounds h
    have measurableStep : Measurable step := (measurable_compactSequenceInitial blank fallback cs).comp
      (measurable_completeCompactCenterFamily stock stockM fallback scale scaleM rounds h)
    let transfer := compactSequenceInitial (m := m) (stock x) fallback cs ∘ completeCompactCenter (stock x) fallback h rounds (scale x)
    have measurableTransfer : Measurable transfer := (measurable_compactSequenceInitial (stock x) fallback cs).comp
      (measurable_completeCompactCenter (stock x) fallback h rounds (scale x))
    change (left.thenFamily right step measurableStep).specialize x =
      (carryCompactCenter (stock x) fallback h (initial x)).thenMachine
        (compactTrainingSequence (stock x) fallback (scale x) rounds cs (initial x)) transfer measurableTransfer
    rw [Family.specialize_thenFamily,show left.specialize x = _ from compactCenterFamily_specialize stock stockM blank fallback initial initialM h x,
      show right.specialize x = _ from ih]
    rfl

end
end Cake.Cubic
