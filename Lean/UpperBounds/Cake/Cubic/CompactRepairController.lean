import Cake.Cubic.PreparedDrain
import Cake.Cubic.CompactBufferRepair

/-! The compact repair runs the same deterministic market preparation as
an independent drain. Its recorded drain packet adds the current old
labels and their precisely priced repair credits before the random phase. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Market Market.RecordedMarket
open DrainTrialInput
open scoped Classical ENNReal BigOperators
noncomputable section

variable {n : ℕ} [NeZero n] {v : Fin n → Valuation}

local instance compactRepairLiveTags : MeasurableSpace (Finset ℕ) := ⊤
set_option synthInstance.maxSize 512

abbrev CompactRepairInput (n : ℕ) := (Fin n → PricedGroup n) × PricedGroup n

def compactRepairRead (x : CompactRepairInput n) : Dialogue (Fin n) (Option (EnteringDrain n)) :=
  independentPrepare x.2

theorem borel_compactRepairRead : BorelFamily (compactRepairRead (n := n)) :=
  borel_independentPrepare.comp measurable_snd

def compactRepairPack (z : CompactRepairInput n × EnteringDrain n) : EnteringDrain n :=
  let p := z.2
  let D : DrainTrialInput n := { p.1 with
    baseAwards := repairOldAwards p.1.scale z.1.1
    baseCredit := repairOldCredit p.1.scale z.1.1 }
  (D, p.2)

omit [NeZero n] in
theorem measurable_compactRepairPack : Measurable (compactRepairPack (n := n)) := by
  let X := CompactRepairInput n × EnteringDrain n
  have drain : Measurable (fun x : X => x.2.1) := measurable_snd.fst
  have scale := measurable_scale.comp drain
  have old : Measurable (fun x : X => x.1.1) := measurable_fst.fst
  have inputs := scale.prodMk old
  have base := measurable_repairOldAwards.comp inputs
  have credit := measurable_repairOldCredit.comp inputs
  have margin : Measurable (fun x : X => x.2.1.baseMargin) := measurable_snd.snd.snd.snd.snd.fst.comp
    (measurable_fields.comp drain)
  have mapped : Measurable (fun x : X => (compactRepairPack x).1) := by
    apply measurable_of_fields
    change Measurable (fun x : X => (x.2.1.scale, x.2.1.u, x.2.1.groups,
      repairOldAwards x.2.1.scale x.1.1, repairOldCredit x.2.1.scale x.1.1, x.2.1.baseMargin, x.2.1.baseCleanup))
    exact scale.prodMk ((measurable_unit.comp drain).prodMk ((measurable_groups.comp drain).prodMk
      (base.prodMk (credit.prodMk (margin.prodMk (measurable_baseCleanup.comp drain))))))
  exact mapped.prodMk measurable_snd.snd

def CompactRepairInput.Good (v : Fin n → Valuation) (x : CompactRepairInput n) : Prop :=
  (∀ i, Sound v (x.1 i)) ∧ Sound v x.2 ∧ (∀ i, 0 < total i x.2) ∧
    ∀ i j, (total i (x.1 j) - total i (x.1 i)) / total i x.2 ≤ 1 / (16 * (n : ℝ)^2)

theorem compactRepairPack_eq (x : CompactRepairInput n) (market : RecordedMarket n (independentTariff n)) :
    compactRepairPack (x,independentData market) = (market.repairedDrainInput x.1, market.normalize) := rfl

theorem compactRepairRead_checked {x : CompactRepairInput n} (good : x.Good v) :
    Checked v (fun out => ∃ p, out = some p ∧ IndependentReady v x.2 p)
      (independentPrepareCharge n) (compactRepairRead x) := independentPrepare_checked good.2.2.1 good.2.1

theorem compactRepairRead_feasible {x : CompactRepairInput n} (good : x.Good v) :
    Feasible v (compactRepairRead x) := independentPrepare_feasible good.2.2.1 good.2.1

theorem IndependentReady.matches_bank {bank : List (Cell n)} {p : EnteringDrain n}
    (ready : IndependentReady v bank p) (sound : Sound v bank) :
    ∃ s : RecordedMarket n (independentTariff n), p = independentData s ∧ s.sound v ∧ s.Capped ∧ s.Basic ∧
      (∀ (A : Type) [AddCommMonoid A] (w : Content A), s.content w = w.cells bank) ∧
      ∀ i, s.chart.rowTotal i = total i bank := by
  obtain ⟨s, eq, valid, capped, basic, partition⟩ := ready.marketExists
  refine ⟨s, eq, valid, capped, basic, partition, fun i => ?_⟩
  have value := partition ℝ (byValue (v i))
  unfold RecordedMarket.content at value
  simp only [cells_actual sound i] at value
  simp_rw [show ∀ p, (byValue (v i)).cells (s.chart.cells p) = total i (s.chart.cells p) from
    fun p => cells_actual (valid p) i] at value
  exact value

theorem compactRepairPack_valid {x : CompactRepairInput n} (good : x.Good v) (population : 2 ≤ n)
    {p : EnteringDrain n} (ready : IndependentReady v x.2 p) : (compactRepairPack (x,p)).1.Valid v := by
  obtain ⟨s,rfl,sound,cap,basic,_,mass⟩ := ready.matches_bank good.2.1
  rw [compactRepairPack_eq]
  have scale : 4*independentTariff n = DrainParameters.priceUnit n := by unfold independentTariff; ring
  apply s.repairedDrainInput_valid sound independentTariff_pos population
    (scale ▸ DrainParameters.priceUnit_small (Nat.zero_lt_of_lt population)) cap basic x.1 good.1
  intro i j
  rw [mass]
  exact good.2.2.2 i j

theorem compactRepairPack_conserve {x : CompactRepairInput n} {p : EnteringDrain n}
    (ready : IndependentReady v x.2 p) {A : Type} [AddCommMonoid A] (w : Content A) :
    (compactRepairPack (x,p)).1.entryContent w = (∑ j, w.cells (x.1 j)) + w.cells x.2 := by
  obtain ⟨s,rfl,_,_,_,partition⟩ := ready.marketExists
  rw [compactRepairPack_eq, repairedDrainInput_content, partition A w]

theorem compactRepairPack_normalize {x : CompactRepairInput n} {p : EnteringDrain n}
    (ready : IndependentReady v x.2 p) (sound : Sound v x.2) (i : Fin n) :
    (compactRepairPack (x,p)).2 i = (total i x.2)⁻¹ := ready.normalize sound i

theorem compactRepairPack_residue_contracts {x : CompactRepairInput n} {p : EnteringDrain n}
    (ready : IndependentReady v x.2 p) (good : x.Good v) (returned : DrainOutput n)
    (bound : ∀ i, (compactRepairPack (x,p)).2 i * total i returned.2 ≤ DrainParameters.residueCap n)
    (i : Fin n) : total i returned.2 ≤ DrainParameters.residueCap n * total i x.2 :=
  ready.residue_contracts good.2.1 good.2.2.1 returned bound i

omit [NeZero n] in
theorem EqualizedResidue.compactRepairInput_good {entering : List (Cell n)} (hn : 2 ≤ n)
    (S : BilateralSplit v entering)
    (R : EqualizedResidue S.allocation (CompactParameters.bufferFraction n S.margin)
      (CompactParameters.comparisonMultiplier n * S.margin)) :
    CompactRepairInput.Good v (R.bins,R.buffer) := by
  have info := R.compactRepair_ready hn S
  exact ⟨R.bins_sound, R.buffer_sound, info.1, info.2.1⟩

theorem compactRepair_finish {entering : List (Cell n)} (hn : 2 ≤ n)
    (S : BilateralSplit v entering)
    (R : EqualizedResidue S.allocation (CompactParameters.bufferFraction n S.margin)
      (CompactParameters.comparisonMultiplier n * S.margin))
    (normalized : ∀ i, S.scale i * total i S.allocation.residue = 1)
    {p : EnteringDrain n} (ready : IndependentReady v R.buffer p) (returned : DrainOutput n)
    (paid : DrainOutputCertified (D := (compactRepairPack ((R.bins,R.buffer),p)).1) (v := v) returned)
    (cap : ∀ i, total i returned.2 ≤ DrainParameters.residueCap n * total i R.buffer) :
    ∃ final : BilateralSplit v entering,
      final.allocation.awards = (fun i => S.allocation.awards i ++ returned.1 i) ∧
      final.allocation.residue = returned.2 ∧ final.scale = S.scale ∧ final.side = S.side ∧ final.margin = S.margin ∧
      ∀ i, final.scale i * total i final.allocation.residue ≤
        CompactParameters.residualFactor * (n : ℝ)^6 * final.margin := by
  obtain ⟨market,rfl,_,_,_,partition⟩ := ready.marketExists
  have checked : DrainOutputCertified (D := market.repairedDrainInput R.bins) (v := v) returned := paid
  let final := R.appendSuccessfulRepair S market (fun x => partition ℕ (atPoint x)) checked
  have small (i : Fin n) : total i returned.2 ≤ total i R.buffer :=
    (cap i).trans (mul_le_of_le_one_left (total_nonneg v _ R.buffer_sound i)
      ((DrainParameters.residueCap_small hn).trans (by norm_num)))
  exact ⟨final,rfl,rfl,rfl,rfl,rfl,R.compactRepair_residue_bound hn S normalized market _ checked small⟩

variable [NeZero (DrainParameters.blockCount n)]

def MarketDrainsPass (C : ℕ) : Prop :=
  ∀ n [NeZero n] [NeZero (DrainParameters.blockCount n)] (a : ℝ)
    (s : RecordedMarket n a) (v : Fin n → Valuation),
    s.sound v → 0 < a → 4 * a = DrainParameters.priceUnit n →
    ∀ (exclude : Option s.Cell) (base : Fin n → PricedGroup n) (credit : Fin n → ℝ)
      (margin : Fin n → Fin n → ℝ) (extra : List (PricedGroup n)),
    let D := s.drainInput exclude base credit margin extra
    ∀ V : D.Valid v, IndependentReady.Passes C (D,s.normalize) V

theorem exists_marketDrainsPass : ∃ C : ℕ, 0 < C ∧ MarketDrainsPass C := by
  obtain ⟨C, positive, bound⟩ := Market.RecordedMarket.exists_drain_probability_constant
  refine ⟨C, positive, ?_⟩
  intro n _ _ a s v sound price scale exclude base credit margin extra
  dsimp only
  intro V π
  exact bound n a s v sound price scale exclude base credit margin extra V (fun _ _ => ∅) (fun _ => ∅) π

theorem IndependentReady.passes_of_market {bank : PricedGroup n} {p : EnteringDrain n}
    (ready : IndependentReady v bank p) (population : 2 ≤ n) (C : ℕ) (passes : MarketDrainsPass C) :
    IndependentReady.Passes C p (ready.valid population) := by
  obtain ⟨s,rfl,sound,_,_,_⟩ := ready.marketExists
  have scale : 4*independentTariff n = DrainParameters.priceUnit n := by unfold independentTariff; ring
  exact passes n (independentTariff n) s v sound independentTariff_pos scale none
    (fun _ => []) (fun _ => 0) (fun _ _ => 0) [] (ready.valid population)

theorem compactRepairPack_passing {x : CompactRepairInput n} (good : x.Good v) (population : 2 ≤ n)
    {p : EnteringDrain n} (ready : IndependentReady v x.2 p) (C : ℕ) (passes : MarketDrainsPass C) :
    IndependentReady.Passes C (compactRepairPack (x,p)) (compactRepairPack_valid good population ready) := by
  obtain ⟨s,rfl,sound,_,_,_⟩ := ready.marketExists
  change IndependentReady.Passes C (s.repairedDrainInput x.1,s.normalize) _
  have scale : 4*independentTariff n = DrainParameters.priceUnit n := by unfold independentTariff; ring
  exact passes n (independentTariff n) s v sound independentTariff_pos scale none
    (repairOldAwards s.rawScale x.1) (repairOldCredit s.rawScale x.1) (fun _ _ => 0) [] _

abbrev CompactRepairState (n C : ℕ) := PreparedDrainState (CompactRepairInput n) (EnteringDrain n) n C

def compactRepairRun (C : ℕ) (x : CompactRepairInput n) : TranscriptMachine (Fin n) (CompactRepairState n C) :=
  PreparedDrain.run borel_compactRepairRead compactRepairPack measurable_compactRepairPack (emptyEnteringDrain n) C x

def compactRepairFamily (C : ℕ) : TranscriptMachine.Family (Fin n) (CompactRepairInput n) (CompactRepairState n C) :=
  PreparedDrain.family borel_compactRepairRead compactRepairPack measurable_compactRepairPack (emptyEnteringDrain n)
    C (fun _ => [],[])

theorem compactRepairFamily_specialize (C : ℕ) (x : CompactRepairInput n) :
    (compactRepairFamily C).specialize x = compactRepairRun C x :=
  PreparedDrain.family_specialize _ _ _ _ _ _ _

def compactRepairOutput (C : ℕ) (x : CompactRepairInput n) (s : CompactRepairState n C) :
    EnteringDrain n × Option (DrainOutput n) :=
  PreparedDrain.output (read := compactRepairRead) compactRepairPack (emptyEnteringDrain n) C x s

theorem measurable_compactRepairOutput (C : ℕ) :
    Measurable (fun z : CompactRepairInput n × CompactRepairState n C => compactRepairOutput C z.1 z.2) :=
  PreparedDrain.measured_output borel_compactRepairRead compactRepairPack measurable_compactRepairPack (emptyEnteringDrain n) C

theorem compactRepair_path {x : CompactRepairInput n} (good : x.Good v) (population : 2 ≤ n)
    (C : ℕ) (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let R := compactRepairRun C x
    let h := R.compile.state π tape j
    (∀ i u a, R.compile.command h = Instruction.ask (.inr (i,u,a)) → a.val ≤ (v i).mass u.val 1) ∧
    (R.compile.command h = Instruction.finish →
      ∃ p out, IndependentReady v x.2 p ∧ compactRepairOutput C x (R.decode h) = (p,some out) ∧
        DrainOutputCertified (D := (compactRepairPack (x,p)).1) (v := v) out ∧
        ∀ i, total i out.2 ≤ DrainParameters.residueCap n * total i x.2) := by
  have path := PreparedDrain.path borel_compactRepairRead compactRepairPack measurable_compactRepairPack
    (emptyEnteringDrain n) C (compactRepairRead_checked good) (compactRepairRead_feasible good)
    (fun _ p => compactRepairPack_valid good population p)
    (fun _ p i => by rw [compactRepairPack_normalize p good.2.1]; exact inv_nonneg.mpr (good.2.2.1 i).le) π tape j
  refine ⟨path.1, fun done => ?_⟩
  obtain ⟨p,out,ready,eq,cert,cap⟩ := path.2 done
  exact ⟨p,out,ready,eq,cert,fun i => compactRepairPack_residue_contracts ready good out cap i⟩

theorem compactRepair_budget {x : CompactRepairInput n} (good : x.Good v) (population : 2 ≤ n)
    (C : ℕ) (passes : MarketDrainsPass C) (π : ReplyPolicy v) :
    let R := compactRepairRun C x
    (∀ᵐ tape ∂tapeLaw, ∃ j : ℕ, R.compile.stopped π tape j) ∧
      (∫⁻ tape, R.compile.totalQueries π tape ∂tapeLaw) ≤
        ((independentPrepareCharge n + (8*C+708)*n^3 : ℕ) : ℝ≥0∞) :=
  PreparedDrain.budget borel_compactRepairRead compactRepairPack measurable_compactRepairPack
    (emptyEnteringDrain n) C (compactRepairRead_checked good) (fun _ p => compactRepairPack_valid good population p)
    (fun _ ready => compactRepairPack_passing good population ready C passes) π

end
end Cake.Cubic
