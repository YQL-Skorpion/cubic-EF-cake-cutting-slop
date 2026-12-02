import Cake.Cubic.CompactRawCouponSetup
import Cake.Cubic.CompactTrainingFamily
import Cake.Cubic.CompactCouponSequence

/-! A measured compact preparation family over preceding recorded
histograms, using actual conditional training and segmented coupons. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market MeasureTheory TranscriptMachine
open scoped Classical
noncomputable section

variable {n q m cap : ℕ} {X : Type*} [MeasurableSpace X]

def rawCompactCheckpoint (stock : Stock q n) (data : CompactPreparedCoupons n q) : CompactCouponCheckpoint n q :=
  some (data, ([],data.live.toList.map stock))

private theorem measurable_rawCompactCheckpoint {stock : X → Stock q n} (stockM : Measurable stock)
    {data : X → CompactPreparedCoupons n q} (dataM : Measurable data) :
    Measurable (fun x => rawCompactCheckpoint (stock x) (data x)) := by
  have groups : Measurable (fun p : Finset (Fin q) × Stock q n => p.1.toList.map p.2) :=
    measurable_from_prod_countable_right (fun live => DrainReserve.measurable_list_map_at live.toList)
  exact measurable_option_some.comp (dataM.prodMk (measurable_const.prodMk (groups.comp
    ((measurable_compactPrepared_live.comp dataM).prodMk stockM))))

variable (stock : X → Stock q n) (scale : X → Fin n → ℝ) (live : X → Finset (Fin q))
  (reserve : X → Fin n → List (PricedGroup n)) (shared irregular : X → List (PricedGroup n))
  (stockM : Measurable stock) (scaleM : Measurable scale) (liveM : Measurable live)
  (reserveM : Measurable reserve) (sharedM : Measurable shared) (irregularM : Measurable irregular)
  (blank : Stock q n) (fallback : Fin q) (pivot : Fin n)

def rawTrainingToCoupons (rounds : ℕ) (centers owners : List (Fin n))
    (p : X × CompactSequenceState n q m centers) : CompactCouponSequenceState n q cap owners :=
  let x := p.1
  let closed := compactTrainingSequenceRead (stock x) fallback (scale x) rounds centers p.2
  let sample := readCompactLedger fallback closed.2
  let setup := rawCompactPrepare (stock x) (scale x) (live x) (reserve x) (shared x) (irregular x) pivot rounds sample
  compactCouponEnter owners (rawCompactCheckpoint (stock x) setup)

include stockM scaleM blank in
theorem measurable_compactTrainingSequenceRead_joint (rounds : ℕ) (centers : List (Fin n)) :
    Measurable (fun p : X × CompactSequenceState n q m centers =>
      compactTrainingSequenceRead (stock p.1) fallback (scale p.1) rounds centers p.2) := by
  induction centers with
  | nil => exact measurable_snd
  | cons h hs ih =>
    let e := MeasurableEquiv.prodSumDistrib X (CompactTrainingStage n q m) (CompactSequenceState n q m hs)
    have left := measurable_completeCompactCenterFamily (m := m) stock stockM fallback scale scaleM rounds h
    have leftSide := ih.comp (measurable_fst.prodMk ((measurable_compactSequenceInitial blank fallback hs).comp left))
    let readTail (p : X × CompactSequenceState n q m hs) :=
      compactTrainingSequenceRead (stock p.1) fallback (scale p.1) rounds hs p.2
    let glue := (Sum.elim (readTail ∘ fun a =>
      (a.1, (compactSequenceInitial blank fallback hs ∘ completeCompactCenterFamily stock fallback scale rounds h) a))
        readTail) ∘ e
    have out : Measurable glue := (leftSide.sumElim ih).comp e.measurable
    have eq : (fun p : X × CompactSequenceState n q m (h::hs) =>
        compactTrainingSequenceRead (stock p.1) fallback (scale p.1) rounds (h::hs) p.2) = glue := by
      funext p
      rcases p with ⟨x, state⟩
      change CompactTrainingStage n q m ⊕ CompactSequenceState n q m hs at state
      cases state
      · cases hs <;> rfl
      · rfl
    rw [eq]
    exact out

set_option maxHeartbeats 1800000 in
include stockM scaleM liveM reserveM sharedM irregularM blank in
theorem measurable_rawTrainingToCoupons (rounds : ℕ) (centers owners : List (Fin n)) :
    Measurable (rawTrainingToCoupons (m := m) (cap := cap) stock scale live reserve shared irregular fallback pivot rounds centers owners) := by
  let P := X × CompactSequenceState n q m centers
  have ledger := measurable_compactTrainingSequenceRead_joint (m := m) stock scale stockM scaleM blank fallback rounds centers
  have sample := (measurable_readCompactLedger (m := m) fallback).comp ledger.snd
  have currentLive : @Measurable P (Finset (Fin q)) _ ⊤ (fun p => live p.1) := fun s _ =>
    (liveM.comp measurable_fst) (s.to_countable.measurableSet)
  have setup := measurable_rawCompactPrepare (stockM.comp (measurable_fst : Measurable (Prod.fst : P → X)))
    (scaleM.comp measurable_fst) currentLive (reserveM.comp measurable_fst) (sharedM.comp measurable_fst)
    (irregularM.comp measurable_fst) sample pivot rounds
  exact (measurable_compactCouponEnter (q := q) (cap := cap) owners).comp
    (measurable_rawCompactCheckpoint (stockM.comp measurable_fst) setup)

def rawThroughCouponFamily (rounds B : ℕ) (centers owners : List (Fin n)) :
    Family (Fin n) X (CompactSequenceState n q m centers ⊕ CompactCouponSequenceState n q cap owners) :=
  let train := compactTrainingFamily stock stockM blank fallback scale scaleM rounds
    (fun x => ((live x,[]) : CompactTrainingLedger n q m)) (liveM.prodMk measurable_const) centers
  let coupon := Family.fromMachine (compactCouponSequence B owners none)
    (fun _ : X => compactCouponEnter owners none) measurable_const
  train.thenFamily coupon (rawTrainingToCoupons stock scale live reserve shared irregular fallback pivot rounds centers owners)
    (measurable_rawTrainingToCoupons stock scale live reserve shared irregular stockM scaleM liveM reserveM sharedM irregularM
      blank fallback pivot rounds centers owners)

set_option maxHeartbeats 1400000 in
include stockM scaleM liveM reserveM sharedM irregularM in
theorem rawThroughCouponFamily_specialize (rounds B : ℕ) (centers owners : List (Fin n)) (x : X) :
    (rawThroughCouponFamily (m := m) (cap := cap) stock scale live reserve shared irregular
      stockM scaleM liveM reserveM sharedM irregularM blank fallback pivot rounds B centers owners).specialize x =
      (compactTrainingSequence (stock x) fallback (scale x) rounds centers ((live x,[]) : CompactTrainingLedger n q m)).thenMachine
        (compactCouponSequence B owners none)
        (fun s => rawTrainingToCoupons stock scale live reserve shared irregular fallback pivot rounds centers owners (x,s))
        ((measurable_rawTrainingToCoupons stock scale live reserve shared irregular stockM scaleM liveM reserveM sharedM irregularM
          blank fallback pivot rounds centers owners).comp (measurable_const.prodMk measurable_id)) := by
  unfold rawThroughCouponFamily
  rw [Family.specialize_thenFamily,compactTrainingFamily_specialize]
  rfl

/-- The exact numeric context handed off by measured irregular refinement. -/
abbrev CompactParameterizedInput (n q : ℕ) := ChartTable n (Fin q) ×
    ((((Fin n → ℝ) × Finset (Fin q)) × ((Fin n → List (PricedGroup n)) × List (PricedGroup n))) × List (PricedGroup n))

def compactRecordedThroughCouponFamily (fallback : Fin q) (pivot : Fin n) (rounds B : ℕ)
    (centers owners : List (Fin n)) : Family (Fin n) (CompactParameterizedInput n q)
      (CompactSequenceState n q m centers ⊕ CompactCouponSequenceState n q cap owners) :=
  rawThroughCouponFamily (fun p => p.1.cells) (fun p => p.2.1.1.1) (fun p => p.2.1.1.2)
    (fun p => p.2.1.2.1) (fun p => p.2.1.2.2) (fun p => p.2.2)
    (measurable_pi_lambda _ fun j => (Market.measurable_chartTable_cells j).comp measurable_fst)
    measurable_snd.fst.fst.fst measurable_snd.fst.fst.snd measurable_snd.fst.snd.fst
    measurable_snd.fst.snd.snd measurable_snd.snd (fun _ => []) fallback pivot rounds B centers owners

set_option maxHeartbeats 3500000 in
theorem compactRecordedThroughCouponFamily_specialize [NeZero n]
    (H : ChartTable n (Fin q)) (S : CompactStock H) (irr : List (PricedGroup n))
    (fallback : Fin q) (pivot : Fin n) (rounds B : ℕ) :
    (compactRecordedThroughCouponFamily (m := m) (cap := cap) fallback pivot rounds B
      (List.finRange n) (List.finRange n)).specialize
      (H, (((S.physicalScale,S.eligibleParents),(S.reserveGroups,S.shared.toList.map fun p => H.cells p.val)),irr)) =
      compactThroughCouponMachine H S irr pivot fallback rounds B := by
  unfold compactRecordedThroughCouponFamily
  rw [rawThroughCouponFamily_specialize]
  rfl

def compactRecordedThroughCouponRead (fallback : Fin q) (pivot : Fin n) (rounds B : ℕ)
    (centers owners : List (Fin n)) :
    CompactParameterizedInput n q × (CompactSequenceState n q m centers ⊕ CompactCouponSequenceState n q cap owners) →
    CompactCouponCheckpoint n q :=
  let X := CompactParameterizedInput n q
  let e := MeasurableEquiv.prodSumDistrib X (CompactSequenceState n q m centers) (CompactCouponSequenceState n q cap owners)
  let left := rawTrainingToCoupons (fun x : X => x.1.cells)
    (fun x => x.2.1.1.1) (fun x => x.2.1.1.2) (fun x => x.2.1.2.1) (fun x => x.2.1.2.2)
    (fun x => x.2.2) fallback pivot rounds centers owners
  compactCouponSequenceRead B owners ∘ ((Sum.elim left Prod.snd) ∘ e)

set_option maxHeartbeats 2600000 in
theorem measurable_compactRecordedThroughCouponRead (fallback : Fin q) (pivot : Fin n) (rounds B : ℕ)
    (centers owners : List (Fin n)) :
    Measurable (compactRecordedThroughCouponRead (m := m) (cap := cap) fallback pivot rounds B centers owners) := by
  let X := CompactParameterizedInput n q
  let e := MeasurableEquiv.prodSumDistrib X (CompactSequenceState n q m centers) (CompactCouponSequenceState n q cap owners)
  have left := measurable_rawTrainingToCoupons (X := X) (m := m) (cap := cap) (fun p => p.1.cells)
    (fun p => p.2.1.1.1) (fun p => p.2.1.1.2) (fun p => p.2.1.2.1) (fun p => p.2.1.2.2) (fun p => p.2.2)
    (measurable_pi_lambda _ fun j => (Market.measurable_chartTable_cells j).comp measurable_fst)
    measurable_snd.fst.fst.fst measurable_snd.fst.fst.snd measurable_snd.fst.snd.fst
    measurable_snd.fst.snd.snd measurable_snd.snd (fun _ => []) fallback pivot rounds centers owners
  exact (measurable_compactCouponSequenceRead B owners).comp ((left.sumElim measurable_snd).comp e.measurable)

end
end Cake.Cubic
