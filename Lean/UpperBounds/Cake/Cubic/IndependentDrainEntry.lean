import Cake.Cubic.DrainVariableRetry
import Cake.Cubic.HistogramRead
import Cake.Cubic.MarketFeasible
import Cake.Cubic.SplitRecursion

/-! Prepare a paid drain from the exact cached bank, with empty old
awards. The market is selected by the deterministic dyadic transcript. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue Market Market.RecordedMarket
open MeasureTheory Set Finset
open scoped Classical BigOperators ENNReal
noncomputable section

variable {n : ℕ} [NeZero n]

abbrev independentTariff (n : ℕ) := DrainParameters.priceUnit n / 4

theorem independentTariff_pos : 0 < independentTariff n :=
  div_pos (DrainParameters.priceUnit_pos (Nat.pos_of_ne_zero (NeZero.ne n))) (by norm_num)

theorem independentTarget_le_budget : DrainParameters.priceUnit n ≤ Market.budget (Fin n) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  apply smallTarget_le_budget
  refine (DrainParameters.priceUnit_small (Nat.pos_of_ne_zero (NeZero.ne n))).trans ?_
  apply one_div_le_one_div_of_le
  · positivity
  · gcongr
    norm_num

def independentData (s : RecordedMarket n (independentTariff n)) : DrainTrialInput.EnteringDrain n :=
  (s.drainInput none (fun _ => []) (fun _ => 0) (fun _ _ => 0) [], s.normalize)

theorem measurable_independentData {P : Type} [Fintype P] [DecidableEq P] [MeasurableSpace P]
    [MeasurableSingletonClass P] :
    Measurable (fun C : ChartTable n P => independentData (ofChart C independentTariff_pos)) :=
  (measurable_independentDrain independentTariff_pos).prodMk (measurable_pi_lambda _ fun i =>
    (measurable_chartTable_total i).inv)

def independentPrepareChart (C : ChartTable n (Fin 1)) :
    Dialogue (Fin n) (Option (DrainTrialInput.EnteringDrain n)) :=
  (prepareDialogue _ (DrainParameters.priceUnit_pos (Nat.pos_of_ne_zero (NeZero.ne n)))
    independentTarget_le_budget (ofChart C (div_pos budget_pos (by norm_num)))).bind
      (fun s => .ret (some (independentData s)))

theorem borel_independentPrepareChart : BorelFamily (independentPrepareChart (n := n)) := by
  have hf : ChartContinuationBorel independentTariff_pos
      (fun s : RecordedMarket n (independentTariff n) => Dialogue.ret (ι := Fin n) (some (independentData s))) := by
    intro P _ _
    letI : MeasurableSpace P := ⊤
    letI : MeasurableSingletonClass P := ⟨fun _ => trivial⟩
    exact BorelFamily.ret (measurable_option_some.comp measurable_independentData)
  exact borel_prepareDialogue_bind _ (DrainParameters.priceUnit_pos (Nat.pos_of_ne_zero (NeZero.ne n)))
    independentTarget_le_budget _ hf (Fin 1)

def independentPrepare (bank : List (Cell n)) : Dialogue (Fin n) (Option (DrainTrialInput.EnteringDrain n)) :=
  (parentTable (fun (_ : Fin 1) => bank)).elim (.ret none) independentPrepareChart

theorem borel_independentPrepare : BorelFamily (independentPrepare (n := n)) := by
  have parent : Measurable (fun bank : List (Cell n) => parentTable (fun (_ : Fin 1) => bank)) :=
    measurable_parentTable.comp (measurable_pi_lambda _ fun _ => measurable_id)
  have yes : BorelFamily (fun z : Unit × ChartTable n (Fin 1) => independentPrepareChart z.2) :=
    borel_independentPrepareChart.comp measurable_snd
  have no : BorelFamily (fun _ : Unit => Dialogue.ret (ι := Fin n) (none : Option (DrainTrialInput.EnteringDrain n))) :=
    BorelFamily.ret measurable_const
  change BorelFamily (fun bank : List (Cell n) =>
    (parentTable (fun (_ : Fin 1) => bank)).elim (Dialogue.ret none) independentPrepareChart)
  exact (borel_option_cases yes no).comp ((measurable_const (a := ())).prodMk parent)

def independentPrepareCharge (n : ℕ) [NeZero n] : ℕ :=
  preparationFuel n (DrainParameters.priceUnit n) independentTarget_le_budget * (n+1)

structure IndependentReady (v : Fin n → Valuation) (bank : List (Cell n))
    (out : DrainTrialInput.EnteringDrain n) : Prop where
  marketExists : ∃ s : RecordedMarket n (independentTariff n),
    out = independentData s ∧ s.sound v ∧ s.Capped ∧ s.Basic ∧
    ∀ (A : Type) [AddCommMonoid A] (w : Content A), s.content w = w.cells bank

private theorem independentPrepareInput {v : Fin n → Valuation} {bank : List (Cell n)}
    (pos : ∀ i, 0 < total i bank) (sound : Sound v bank) :
    ∃ C : ChartTable n (Fin 1), parentTable (fun (_ : Fin 1) => bank) = some C ∧ C.cells = fun _ => bank := by
  have good : (∀ i, 0 < ∑ j : Fin 1, total i ((fun _ => bank) j)) ∧
      ∀ i (j : Fin 1), 0 ≤ total i ((fun _ => bank) j) :=
    ⟨fun i => by simpa using pos i, fun i _ => total_nonneg v bank sound i⟩
  exact ⟨⟨fun _ => bank, good.1, good.2⟩, by unfold parentTable; rw [dif_pos good], rfl⟩

theorem independentPrepare_checked {v : Fin n → Valuation} {bank : List (Cell n)}
    (pos : ∀ i, 0 < total i bank) (sound : Sound v bank) :
    Dialogue.Checked v (fun out => ∃ p, out = some p ∧ IndependentReady v bank p)
      (independentPrepareCharge n) (independentPrepare bank) := by
  obtain ⟨C,thenTable,table⟩ := independentPrepareInput pos sound
  unfold independentPrepare independentPrepareChart independentPrepareCharge
  rw [thenTable]
  simp only [Option.elim_some]
  have caches (i : Fin 1) : Sound v (C.cells i) := by rw [table]; exact sound
  refine (Nat.add_zero _ ▸ (prepareDialogue_checked_basic _
    (DrainParameters.priceUnit_pos (Nat.pos_of_ne_zero (NeZero.ne n))) independentTarget_le_budget v
    (ofChart C (div_pos budget_pos (by norm_num))) caches).bind (n := 0)
    (fun s => .ret (some (independentData s))) (fun s q => .ret
      ⟨independentData s,rfl,⟨s,rfl,q.1.sound,q.1.capped,q.2,?_⟩⟩))
  intro A _ w
  refine (q.1.conserve A w).trans ?_
  change (∑ i : Fin 1, w.cells (C.cells i)) = w.cells bank
  rw [table]
  simp

theorem independentPrepare_feasible {v : Fin n → Valuation} {bank : List (Cell n)}
    (pos : ∀ i, 0 < total i bank) (sound : Sound v bank) :
    Dialogue.Feasible v (independentPrepare bank) := by
  obtain ⟨C,table,shape⟩ := independentPrepareInput pos sound
  unfold independentPrepare independentPrepareChart
  rw [table]
  simp only [Option.elim_some]
  apply (prepareDialogue_feasible _ (DrainParameters.priceUnit_pos (Nat.pos_of_ne_zero (NeZero.ne n)))
    independentTarget_le_budget (ofChart C (div_pos budget_pos (by norm_num))) ?_).bind_all
  · intro s
    exact .ret _
  · intro j
    change Sound v (C.cells j)
    rw [shape]
    exact sound

namespace IndependentReady

variable {v : Fin n → Valuation} {bank : List (Cell n)} {out : DrainTrialInput.EnteringDrain n}

theorem valid (good : IndependentReady v bank out) (population : 2 ≤ n) : out.1.Valid v := by
  obtain ⟨s,rfl,sound,cap,basic,_⟩ := good.marketExists
  have unit : 4*independentTariff n = DrainParameters.priceUnit n := by unfold independentTariff; ring
  apply s.drainInput_valid none sound independentTariff_pos population
    (unit ▸ DrainParameters.priceUnit_small (Nat.zero_lt_of_lt population)) cap basic
  · intro _
    simp [Sound]
  · intro i j
    simp [pricedRowValue, total]
  · intro _
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    exact ⟨le_rfl,by have := independentTariff_pos (n := n); positivity⟩
  · simp
  · simp

theorem conserve (good : IndependentReady v bank out) {A : Type} [AddCommMonoid A] (w : Content A) :
    out.1.entryContent w = w.cells bank := by
  obtain ⟨s,rfl,_,_,_,conserve⟩ := good.marketExists
  rw [independentData, drainInput_entryContent]
  simpa [includedIndices, content] using conserve A w

theorem normalize (good : IndependentReady v bank out) (sound : Sound v bank) (i : Fin n) :
    out.2 i = (total i bank)⁻¹ := by
  obtain ⟨s,rfl,each,_,_,same⟩ := good.marketExists
  have content := same ℝ (byValue (v i))
  unfold RecordedMarket.content at content
  simp only [cells_actual sound i] at content
  simp_rw [show ∀ p, (byValue (v i)).cells (s.chart.cells p) = total i (s.chart.cells p) from
    fun p => cells_actual (each p) i] at content
  exact congrArg (fun z : ℝ => z⁻¹) content

theorem baseMargin_zero (good : IndependentReady v bank out) (i j : Fin n) :
    out.1.baseMargin i j = 0 := by
  obtain ⟨s,rfl,_,_,_,_⟩ := good.marketExists
  rfl

def toPartial (good : IndependentReady v bank out) (population : 2 ≤ n)
    (returned : DrainOutput n) (paid : DrainTrialInput.DrainOutputCertified (D := out.1) (v := v) returned) :
    PartialBankAllocation v bank := by
  refine ⟨returned.1, returned.2, fun x => (paid.conserve (atPoint x)).trans (good.conserve (atPoint x)),
    ?_, paid.residueSound, paid.residuePositive⟩
  intro i j
  have bound := paid.margin i j
  rw [good.baseMargin_zero i j] at bound
  change 0 - 0 + 0 ≤ out.1.scale i * total i (returned.1 i) -
    out.1.scale i * total i (returned.1 j) at bound
  have favorable : out.1.scale i * total i (returned.1 j) ≤ out.1.scale i * total i (returned.1 i) :=
    by linarith only [bound]
  rw [cells_actual (paid.awardsSound i), cells_actual (paid.awardsSound j)]
  exact le_of_mul_le_mul_left favorable ((good.valid population).scalePositive i)

theorem residue_contracts (good : IndependentReady v bank out)
    (sound : Sound v bank) (positive : ∀ i, 0 < total i bank)
    (returned : DrainOutput n)
    (bound : ∀ i, out.2 i * total i returned.2 ≤ DrainParameters.residueCap n) (i : Fin n) :
    total i returned.2 ≤ DrainParameters.residueCap n * total i bank := by
  have h := bound i
  rw [good.normalize sound i, ← div_eq_inv_mul] at h
  exact (div_le_iff₀ (positive i)).mp h

end IndependentReady
end
end Cake.Cubic
