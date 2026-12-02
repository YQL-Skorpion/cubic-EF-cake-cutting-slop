import Cake.Cubic.FarDrainCertified
import Cake.Cubic.HistogramOpening
import Cake.Cubic.PreparedDrain

/-! Execute the complete failed-histogram opening branch, from the public
failed-row test through actual paid retries. -/

namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Dialogue Market MeasureTheory Set Finset
open Cake.Cubic.TranscriptMachine Cake.Cubic.DrainTrialInput
open scoped Classical ENNReal BigOperators
noncomputable section

variable {n q : ℕ} [NeZero n] [NeZero (DrainParameters.blockCount n)]

local instance farProcFinset : MeasurableSpace (Finset (Fin n)) := ⊤
local instance farProcLiveTags : MeasurableSpace (Finset ℕ) := ⊤
set_option synthInstance.maxSize 512

abbrev FarArguments (n q : ℕ) := Histogram n q × Fin n
abbrev FarProcedureState (n q C : ℕ) := PreparedDrainState (FarArguments n q) (FarDrainData n) n C

def farArguments (ref : Fin n) (β : ℝ) (H : Histogram n q) : FarArguments n q :=
  (H,(failedHistogramRow H ref β).getD ref)

theorem measurable_farArguments (ref : Fin n) (β : ℝ) :
    Measurable (farArguments (q := q) ref β) :=
  measurable_id.prodMk ((measurable_option_getD ref).comp (measurable_failedHistogramRow ref β))

def farRead (ref : Fin n) (x : FarArguments n q) := farPrepare x.1 x.2 ref

theorem borel_farRead (ref : Fin n) : BorelFamily (farRead (q := q) ref) := by
  intro cursor fuel
  have rows : Measurable (fun p : Fin n × (Histogram n q × AnswerTape) =>
      ((farPrepare p.2.1 p.1 ref).replay p.2.2 cursor fuel).observation) :=
    measurable_from_prod_countable_right (fun row => borel_farPrepare row ref cursor fuel)
  exact rows.comp (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))

def farPack (z : FarArguments n q × FarDrainData n) : EnteringDrain n := z.2.1

theorem measurable_farPack : Measurable (farPack (n := n) (q := q)) := measurable_snd.fst

def farBlank (n : ℕ) : FarDrainData n := (emptyEnteringDrain n,∅,0)

def farOpeningOutput (ret : FarDrainData n × Option (DrainOutput n)) : OpeningData n :=
  let out := ret.2.getD (BankEntry.emptyAwards n,[])
  (out.1,some (ret.1.2.1,out.2,ret.1.1.1.scale,ret.1.2.2))

theorem measurable_farOpeningOutput : Measurable (farOpeningOutput (n := n)) := by
  let E := FarDrainData n × Option (DrainOutput n)
  have out : Measurable (fun z : E => z.2.getD (BankEntry.emptyAwards n,[])) :=
    (measurable_option_getD _).comp measurable_snd
  have scale : Measurable (fun z : E => z.1.1.1.scale) :=
    measurable_scale.comp measurable_fst.fst.fst
  exact out.fst.prodMk (measurable_option_some.comp (measurable_fst.snd.fst.prodMk
    (out.snd.prodMk (scale.prodMk measurable_fst.snd.snd))))

def farProcedureData (C : ℕ) (ref : Fin n) (β : ℝ) (z : Histogram n q × FarProcedureState n q C) :
    FarDrainData n × Option (DrainOutput n) :=
  PreparedDrain.output (read := farRead ref) farPack (farBlank n) C
    (farArguments ref β z.1) z.2

theorem measurable_farProcedureData (C : ℕ) (ref : Fin n) (β : ℝ) :
    Measurable (farProcedureData (q := q) C ref β) := by
  let args : Histogram n q × FarProcedureState n q C → FarArguments n q × FarProcedureState n q C :=
    fun z => (farArguments ref β z.1,z.2)
  have argsM : Measurable args :=
    ((measurable_farArguments ref β).comp measurable_fst).prodMk measurable_snd
  have readM := PreparedDrain.measured_output (borel_farRead (q := q) ref)
    farPack measurable_farPack (farBlank n) C
  have eq : farProcedureData C ref β = (fun p : FarArguments n q × FarProcedureState n q C =>
      PreparedDrain.output (read := farRead ref) farPack (farBlank n) C p.1 p.2) ∘ args := rfl
  rw [eq]
  exact readM.comp argsM

def farProcedure (C : ℕ) (ref : Fin n) (β : ℝ) (qpos : 0 < q) : HistogramProcedure n q where
  State := FarProcedureState n q C
  measured := inferInstance
  controller := (PreparedDrain.family (borel_farRead ref) farPack measurable_farPack (farBlank n)
    C (histogramDefault n q qpos,ref)).reparam (farArguments ref β) (measurable_farArguments ref β)
  output := farOpeningOutput ∘ farProcedureData C ref β
  outputMeasured := measurable_farOpeningOutput.comp (measurable_farProcedureData C ref β)

theorem farProcedure_specialize (C : ℕ) (ref : Fin n) (β : ℝ) (qpos : 0 < q) (H : Histogram n q) :
    (farProcedure C ref β qpos).controller.specialize H =
      PreparedDrain.run (borel_farRead ref) farPack measurable_farPack (farBlank n) C (farArguments ref β H) :=
  PreparedDrain.family_specialize _ _ _ _ _ _ _

def farBudgetCoefficient (β : ℝ) (C : ℕ) : ℕ :=
  ⌈8234 / farConstant + farScanConstant β farConstant + 1⌉₊ + (8*C+708)

theorem farBudget_bound (C : ℕ) {β : ℝ} (positive : 0 < β) :
    farSplitCharge n β farConstant farConstant_small + (8*C+708)*n^3 ≤ farBudgetCoefficient β C*n^3 := by
  have cap := farSplitCharge_cubic (k := n) positive farConstant_pos farConstant_small
  have casts : (farSplitCharge n β farConstant farConstant_small : ℝ) ≤
      (⌈8234 / farConstant + farScanConstant β farConstant + 1⌉₊ : ℕ) * (n : ℝ)^3 :=
    cap.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  have nat : farSplitCharge n β farConstant farConstant_small ≤
      ⌈8234 / farConstant + farScanConstant β farConstant + 1⌉₊ * n^3 := by exact_mod_cast casts
  rw [farBudgetCoefficient, Nat.add_mul ⌈8234 / farConstant + farScanConstant β farConstant + 1⌉₊ (8*C+708) (n^3)]
  exact Nat.add_le_add_right nat _

theorem farProcedure_correct (C : ℕ) (population : 2 ≤ n) (passing : MarketDrainsPass C)
    (ref : Fin n) (qpos : 0 < q) {β : ℝ} (hβ : 0 < β) :
    (farProcedure C ref β qpos).LocalCorrect ref (farPolynomial β)
      ((farBudgetCoefficient β C*n^3 : ℕ) : ℝ≥0∞)
      (fun H => (failedHistogramRow H ref β).isSome = true) := by
  have entry (H : Histogram n q) (someRow : (failedHistogramRow H ref β).isSome = true) :
      β / (n : ℝ) ≤ histogramDiscrepancy H (farArguments ref β H).2 ref := by
    cases rowEq : failedHistogramRow H ref β with
    | none => simp [rowEq] at someRow
    | some row =>
      have score := (failedHistogramRow_correct H ref β).1 row rowEq
      simpa [farArguments,rowEq] using score.le
  constructor
  · intro v bank valid H hist fail π
    dsimp only
    rw [farProcedure_specialize]
    let x := farArguments ref β H
    have cert : Checked v (fun out => ∃ data, out = some data ∧ FarReady v H x.2 ref β data)
        (farSplitCharge n β farConstant farConstant_small) (farRead ref x) :=
      farPrepare_checked H x.2 ref hβ (entry H fail) hist.sound
    have bounds := PreparedDrain.budget (borel_farRead ref) farPack measurable_farPack (farBlank n) C cert
      (fun y c => FarReady.valid c population) (fun _ c => c.passing population passing) π
    exact ⟨bounds.1, bounds.2.trans (by exact_mod_cast farBudget_bound (n := n) C hβ)⟩
  · intro v bank valid H hist fail π tape j
    dsimp only
    rw [farProcedure_specialize]
    let x := farArguments ref β H
    have check : Checked v (fun out => ∃ data, out = some data ∧ FarReady v H x.2 ref β data)
        (farSplitCharge n β farConstant farConstant_small) (farRead ref x) :=
      farPrepare_checked H x.2 ref hβ (entry H fail) hist.sound
    have safe := farPrepare_feasible H x.2 ref hβ (entry H fail) hist.sound
    have ran := PreparedDrain.path (borel_farRead ref) farPack measurable_farPack (farBlank n) C check safe
      (fun y c => FarReady.valid c population) (fun y c => c.norm_nonnegative) π tape j
    refine ⟨ran.1,fun done => ?_⟩
    obtain ⟨y,out,ready,returns,physical,_⟩ := ran.2 done
    let R := PreparedDrain.run (borel_farRead ref) farPack measurable_farPack (farBlank n) C x
    change OpeningCertified (farPolynomial β) (v := v) (bank := bank)
      (farOpeningOutput (PreparedDrain.output (read := farRead ref) farPack (farBlank n) C x
        (R.decode (R.compile.state π tape j))))
    rw [returns]
    exact ready.certified_opening hβ population valid.sound hist.sound hist.contents out physical

end
end Cake.Cubic
