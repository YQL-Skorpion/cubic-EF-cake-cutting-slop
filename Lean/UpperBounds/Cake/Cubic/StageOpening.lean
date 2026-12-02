import Cake.Cubic.RepeatDrainCorrect
import Cake.Cubic.CompactSplitExit

/-! The protected awards and unprotected positive bank at the end of a
split trial. Independent drains tighten the polynomial residue-to-margin
ratio before handing the bank to the smaller side. -/

namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical MeasureTheory Finset Set
open scoped Classical ENNReal
noncomputable section

abbrev OpeningSplitData (n : ℕ) := Finset (Fin n) × List (Cell n) × (Fin n → ℝ) × ℝ
abbrev OpeningData (n : ℕ) := BankAwards n × Option (OpeningSplitData n)

local instance openingSideSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤

def BilateralSplit.openingData {n : ℕ} {v : Fin n → Valuation} {bank : List (Cell n)}
    (S : BilateralSplit v bank) : OpeningData n :=
  (S.allocation.awards,some (S.side,S.allocation.residue,S.scale,S.margin))

inductive OpeningCertified {n : ℕ} (F : ℝ) {v : Fin n → Valuation} {bank : List (Cell n)} :
    OpeningData n → Prop
  | complete (A : FairBankAllocation v bank) : OpeningCertified F (A.awards,none)
  | split (A : BilateralSplit v bank)
      (size : ∀ i, A.scale i * total i A.allocation.residue ≤ F * (n : ℝ)^6 * A.margin) :
      OpeningCertified F A.openingData

structure OpeningStage (n : ℕ) where
  State : Type
  measuredState : MeasurableSpace State
  machine : @TranscriptMachine (Fin n) State inferInstance measuredState
  enter : List (Cell n) → State
  measuredEnter : @Measurable (List (Cell n)) State inferInstance measuredState enter
  result : State → OpeningData n
  measuredResult : @Measurable State (OpeningData n) measuredState inferInstance result

attribute [instance] OpeningStage.measuredState

namespace OpeningStage

variable {n : ℕ} (S : OpeningStage n)

def run (bank : List (Cell n)) : TranscriptMachine (Fin n) S.State :=
  {S.machine with initial := S.enter bank}

structure Correct (factor : ℝ) (cost : ℝ≥0∞) : Prop where
  cost_bound : ∀ v bank, PositiveBank v bank → ∀ π : ReplyPolicy v,
    (∀ᵐ tape ∂tapeLaw, ∃ m, (S.run bank).compile.stopped π tape m) ∧
    (∫⁻ tape, (S.run bank).compile.totalQueries π tape ∂tapeLaw) ≤ cost
  path : ∀ v bank, PositiveBank v bank → ∀ π : ReplyPolicy v, ∀ tape j,
    let M := S.run bank
    let h := M.compile.state π tape j
    (∀ i x a, M.compile.command h = Instruction.ask (.inr (i,x,a)) → a.val ≤ (v i).mass x.val 1) ∧
    (M.compile.command h = Instruction.finish →
      OpeningCertified factor (v := v) (bank := bank) (S.result (M.decode h)))

end OpeningStage

section Trim

variable {n : ℕ} [NeZero n] [NeZero (DrainParameters.blockCount n)] (C m : ℕ)

abbrev TrimState (n C m : ℕ) := OpeningData n × (Unit ⊕ RepeatDrainState n C m)

def trimInit (data : OpeningData n) : TrimState n C m :=
  (data, data.2.elim (.inl ()) (fun s => .inr (repeatDrainInitial n C m s.2.1)))

theorem measurable_trimInit : Measurable (trimInit (n := n) C m) := by
  let A := OpeningSplitData n
  let e := MeasurableEquiv.prodSumDistrib (BankAwards n) A Unit
  have withBank : Measurable (fun x : BankAwards n × A =>
      (Sum.inr (repeatDrainInitial n C m x.2.2.1) : Unit ⊕ RepeatDrainState n C m)) :=
    measurable_inr.comp ((measurable_repeatDrainInitial n C m).comp measurable_snd.snd.fst)
  have empty : Measurable (fun _ : BankAwards n × Unit =>
      (Sum.inl () : Unit ⊕ RepeatDrainState n C m)) := measurable_const
  have moves := ((withBank.sumElim empty).comp e.measurable).comp
    (measurable_fst.prodMk (measurable_optionCoordinates.comp measurable_snd))
  apply measurable_id.prodMk
  convert moves using 1
  funext p
  rcases p with ⟨_,_ | _⟩ <;> rfl

def trimMachine (init : TrimState n C m) : TranscriptMachine (Fin n) (TrimState n C m) where
  initial := init
  instruction s := s.2.elim (fun _ => Instruction.finish) (repeatDrainMachine n C m []).instruction
  instructionMeasurable := (measurable_const.sumElim (repeatDrainMachine n C m []).instructionMeasurable).comp measurable_snd
  receive s := (s.1.1,s.1.2.elim (fun _ => .inl ())
    (fun state => .inr ((repeatDrainMachine n C m []).receive (state,s.2))))
  receiveMeasurable := by
    apply measurable_fst.fst.prodMk
    let e := MeasurableEquiv.sumProdDistrib Unit (RepeatDrainState n C m) TranscriptEvent
    have no : Measurable (fun _ : Unit × TranscriptEvent => (Sum.inl () : Unit ⊕ RepeatDrainState n C m)) :=
      measurable_const
    have yes : Measurable (fun z => (Sum.inr ((repeatDrainMachine n C m []).receive z) :
        Unit ⊕ RepeatDrainState n C m)) :=
      measurable_inr.comp (repeatDrainMachine n C m []).receiveMeasurable
    convert ((no.sumElim yes).comp e.measurable).comp (measurable_fst.snd.prodMk measurable_snd) using 1
    funext z
    rcases z with ⟨⟨_,_ | _⟩,_⟩ <;> rfl
  allocation _ := fun _ => ∅

def trimResult (s : TrimState n C m) : BankStageResult n :=
  s.2.elim (fun _ => (s.1.1,none)) (fun t =>
    let out := repeatDrainReadout n C m t
    (fun i => s.1.1 i ++ out.1 i,s.1.2.map fun d => (d.1,out.2)))

theorem trimResult_noChild (a : BankAwards n) :
    trimResult C m (trimInit C m (a,none)) = (a,none) := rfl

theorem trimResult_split {v : Fin n → Valuation} {bank : List (Cell n)} (A : BilateralSplit v bank)
    {F : ℝ} (fPos : 0 < F)
    (ratio : ∀ i, A.scale i * total i A.allocation.residue ≤ F * (n : ℝ)^6 * A.margin)
    (shrinks : DrainParameters.residueCap n ^ m ≤ 1/(F * (n : ℝ)^6))
    (s : RepeatDrainState n C m) (ret : RepeatDrainPost v A.allocation.residue m (repeatDrainReadout n C m s)) :
    BankStageCertified (v := v) (bank := bank) (trimResult C m (A.openingData,.inr s)) := by
  obtain ⟨adjusted,result,small⟩ := ret
  have positive : 0 < F * (n : ℝ)^6 := by
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    positivity
  have fit := A.shrink_pays_margin adjusted positive ratio
    (fun i => (small i).trans (mul_le_mul_of_nonneg_right shrinks (A.allocation.residue_positive i).le))
  unfold trimResult
  simp only [Sum.elim_inr, BilateralSplit.openingData, result, Option.map_some]
  exact BankStageCertified.split (A.appendDrain adjusted) fit

end Trim
end
end Cake.Cubic
