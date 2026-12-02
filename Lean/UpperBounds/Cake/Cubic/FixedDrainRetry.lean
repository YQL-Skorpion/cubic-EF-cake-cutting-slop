import Cake.Cubic.RetryMachinePadding
import Cake.Cubic.DrainTrialFixedProbability
import Cake.Cubic.DrainStagedBounds
import Cake.Cubic.DrainTrialMarketProbability

/-! Run the complete fixed-input drain controller in aligned retry windows.
Stopping late in the local block cannot commit an unfinished result. -/

namespace Cake.Cubic.DrainTrialInput

open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Dialogue MeasureTheory Set
open Cake.Cubic.TranscriptMachine
open scoped ENNReal Classical
noncomputable section

variable {n t : ℕ} [NeZero (DrainParameters.blockCount n)]

local instance retryDrainTags : MeasurableSpace (Finset ℕ) := ⊤

theorem defaultDrainHorizon_pos (n t : ℕ) [NeZero (DrainParameters.blockCount n)] (hn : 0 < n) :
    0 < defaultDrainHorizon n t := by
  have draws := Nat.mul_pos hn (Nat.pos_of_ne_zero (NeZero.ne (DrainParameters.blockCount n)))
  unfold defaultDrainHorizon
  omega

variable {D : DrainTrialInput n}

def fixedDrainTrial (nonempty : ∀ h, 0 < (D.trainingStock h).length) (pivot : Fin n)
    (normalize : Fin n → ℝ) (fallback : Allocation (Fin n)) :
    CappedTrial (Fin n) (FullDrainState n t (DrainParameters.blockCount n) (DrainParameters.couponCount n)) :=
  { machine := D.fullDrainMachine nonempty pivot (normalize, DrainParameters.residueCap n)
      (fun _ => fallback) fallback
    accepts := {s | (D.fullDrainReadout nonempty pivot (normalize, DrainParameters.residueCap n) s).isSome}
    measurable_accepts := (measurable_option_isSome.comp
      (D.measurable_fullDrainReadout nonempty pivot (normalize, DrainParameters.residueCap n)))
      (measurableSet_singleton true)
    windowTail := defaultDrainHorizon n t - 1 }

theorem fixedDrainTrial_length (hn : 0 < n) (nonempty : ∀ h, 0 < (D.trainingStock h).length)
    (pivot : Fin n) (normalize : Fin n → ℝ) (fallback : Allocation (Fin n)) :
    (fixedDrainTrial (t := t) nonempty pivot normalize fallback).length = defaultDrainHorizon n t := by
  have positive := defaultDrainHorizon_pos n t hn
  change defaultDrainHorizon n t - 1 + 1 = defaultDrainHorizon n t
  omega

theorem fixedDrainTrial_rejects_eq {v : Fin n → Valuation} (π : ReplyPolicy v)
    (hn : 0 < n) (nonempty : ∀ h, 0 < (D.trainingStock h).length)
    (pivot : Fin n) (normalize : Fin n → ℝ) (fallback : Allocation (Fin n))
    (stops : ∀ tape, (D.fullDrainMachine (t := t) (r := DrainParameters.blockCount n)
      (m := DrainParameters.couponCount n) nonempty pivot (normalize,DrainParameters.residueCap n)
      (fun _ => fallback) fallback).compile.stopped π tape (defaultDrainHorizon n t)) :
    let T := fixedDrainTrial (t := t) nonempty pivot normalize fallback
    T.rejects π = {tape | D.fullDrainReadout nonempty pivot (normalize, DrainParameters.residueCap n)
      (T.machine.decode (T.machine.compile.state π tape (defaultDrainHorizon n t))) = none} := by
  dsimp only
  ext tape
  unfold CappedTrial.rejects
  rw [Set.mem_preimage, CappedTrial.trialState_matches]
  rw [fixedDrainTrial_length hn nonempty pivot normalize fallback]
  have done := stops tape
  change ¬(_ ∈ (fixedDrainTrial (t := t) nonempty pivot normalize fallback).accepted) ↔ _
  unfold CappedTrial.accepted
  rw [Set.mem_inter_iff]
  let T := fixedDrainTrial (t := t) nonempty pivot normalize fallback
  have measuredDone : T.machine.decode (T.machine.compile.state π tape (defaultDrainHorizon n t)) ∈
      T.machine.finished := done
  rw [and_iff_right measuredDone]
  change ¬Option.isSome _ = true ↔ _
  cases out : D.fullDrainReadout nonempty pivot (normalize, DrainParameters.residueCap n)
    ((fixedDrainTrial (t := t) nonempty pivot normalize fallback).machine.decode
      ((fixedDrainTrial (t := t) nonempty pivot normalize fallback).machine.compile.state π tape
        (defaultDrainHorizon n t))) <;> simp [out]

theorem defaultDrainHorizon_cubic (C n : ℕ) (hn : 2 ≤ n) :
    defaultDrainHorizon n (C*n) ≤ (4*C+354)*n^3 := by
  have step : n+1 ≤ 2*n := by omega
  have square : n^2 ≤ n^3 := by
    rw [pow_succ]
    exact (Nat.le_mul_of_pos_right _ (by omega))
  have trainingQuery : n*(C*n*(n+1)) ≤ 2*C*n^3 := by
    calc
      _ ≤ n*(C*n*(2*n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ step)
      _ = _ := by ring
  have trainingDraw : n*(C*n+C*n) ≤ 2*C*n^3 := by
    rw [show n*(C*n+C*n) = 2*C*n^2 by ring]
    exact Nat.mul_le_mul_left _ square
  have reserve : n*DrainParameters.blockCount n ≤ 258*n^3 := by
    calc
      _ ≤ n*(258*n) := Nat.mul_le_mul_left _ (DrainParameters.blockCount_le_population hn)
      _ = 258*n^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ square
  have couponDraw : n*(16*n)+n*(16*n) ≤ 32*n^3 := by
    rw [show n*(16*n)+n*(16*n) = 32*n^2 by ring]
    exact Nat.mul_le_mul_left _ square
  have couponQuery : n*(16*n*(2*(n+1))) ≤ 64*n^3 := by
    calc
      _ ≤ n*(16*n*(2*(2*n))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ step))
      _ = _ := by ring
  unfold defaultDrainHorizon trainingHorizon couponHorizon DrainParameters.couponCount
  have eq : (4*C+354)*n^3 = 2*C*n^3 + 2*C*n^3 + 258*n^3 + (32*n^3 + 64*n^3) :=
    by ring
  rw [eq]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add trainingDraw trainingQuery) reserve)
    (Nat.add_le_add couponDraw couponQuery)

theorem fixedDrainTrial_stops {v : Fin n → Valuation} (V : D.Valid v)
    (normalize : Fin n → ℝ) (fallback : Allocation (Fin n)) (π : ReplyPolicy v) (tape : RandomTape) :
    (fixedDrainTrial (t := t) (D.trainingStock_positive V) (D.firstBuyer V) normalize fallback).machine.compile.stopped
      π tape (defaultDrainHorizon n t) :=
  (D.stagedDrainOutput_checked (t := t) (r := DrainParameters.blockCount n)
    (m := DrainParameters.couponCount n) V π tape (normalize, DrainParameters.residueCap n) (fun _ => fallback) fallback).1

set_option synthInstance.maxSize 512 in
theorem fixedDrainTrial_retry_budget {v : Fin n → Valuation} (V : D.Valid v) (C : ℕ)
    (normalize : Fin n → ℝ) (fallback : Allocation (Fin n))
    (uniform : ∀ π : ReplyPolicy v,
      let T := fixedDrainTrial (t := C*n) (D.trainingStock_positive V) (D.firstBuyer V) normalize fallback
      tapeLaw {tape | D.fullDrainReadout (D.trainingStock_positive V) (D.firstBuyer V)
        (normalize, DrainParameters.residueCap n)
        (T.machine.decode (T.machine.compile.state π tape (defaultDrainHorizon n (C*n)))) = none} ≤
        ENNReal.ofReal (4 / 100)) (π : ReplyPolicy v) :
    let T := fixedDrainTrial (t := C*n) (D.trainingStock_positive V) (D.firstBuyer V) normalize fallback
    (∀ᵐ tape ∂tapeLaw, ∃ j, (T.retry fallback).compile.stopped π tape j) ∧
      (∫⁻ tape, (T.retry fallback).compile.totalQueries π tape ∂tapeLaw) ≤
        (((8*C+708)*n^3 : ℕ) : ℝ≥0∞) := by
  let T := fixedDrainTrial (t := C*n) (D.trainingStock_positive V) (D.firstBuyer V) normalize fallback
  have hn : 0 < n := Nat.zero_lt_of_lt V.population
  have reject (policy : ReplyPolicy v) : tapeLaw (T.rejects policy) ≤ 2⁻¹ := by
    have eq := fixedDrainTrial_rejects_eq (t := C*n) policy hn (D.trainingStock_positive V)
      (D.firstBuyer V) normalize fallback (fixedDrainTrial_stops (t := C*n) V normalize fallback policy)
    change T.rejects policy = _ at eq
    rw [eq]
    apply (uniform policy).trans
    have half : ENNReal.ofReal ((2 : ℝ)⁻¹) = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    exact (ENNReal.ofReal_le_ofReal (by norm_num : (4 / 100 : ℝ) ≤ 2⁻¹)).trans_eq half
  obtain ⟨stops, cost⟩ := T.retry_budget fallback π (failure := 2⁻¹) (by norm_num) reject
  refine ⟨stops, cost.trans ?_⟩
  have len : T.length ≤ (4*C+354)*n^3 := by
    rw [fixedDrainTrial_length hn (D.trainingStock_positive V) (D.firstBuyer V) normalize fallback]
    exact defaultDrainHorizon_cubic C n V.population
  have inverse : (1-(2⁻¹ : ℝ≥0∞))⁻¹ = 2 := by norm_num
  rw [inverse, ← Nat.cast_ofNat (R := ℝ≥0∞) (n := 2), ← Nat.cast_mul]
  exact_mod_cast (show T.length*2 ≤ (8*C+708)*n^3 by
    calc
      _ ≤ ((4*C+354)*n^3)*2 := Nat.mul_le_mul_right _ len
      _ = _ := by ring)

end
end Cake.Cubic.DrainTrialInput
