import Cake.Cubic.StageTrim

/-! Combine the opening's physical split certificate with the measured
residue shrink. The resulting stage matches the recursive compiler's
interface and retains one transcript for all queried phases. -/

namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical MeasureTheory Set
open Cake.Cubic.TranscriptMachine
open scoped Classical ENNReal
noncomputable section

variable {n : ℕ} [NeZero n] [NeZero (DrainParameters.blockCount n)]
  (opening : OpeningStage n) (C m : ℕ)

local instance closedSideSpace : MeasurableSpace (Finset (Fin n)) := ⊤

def prepareTrim (s : opening.State) : TrimState n C m :=
  trimInit C m (opening.result s)

theorem measurable_prepareTrim : Measurable (prepareTrim opening C m) :=
  (measurable_trimInit C m).comp opening.measuredResult

def closedStage : BankStage n where
  State := opening.State ⊕ TrimState n C m
  measuredState := inferInstance
  machine := (opening.run []).thenMachine (trimMachine C m (trimInit C m (BankEntry.emptyAwards n,none)))
    (prepareTrim opening C m) (measurable_prepareTrim opening C m)
  enter bank := .inl (opening.enter bank)
  measuredEnter := measurable_inl.comp opening.measuredEnter
  result out := trimResult C m (rightState (prepareTrim opening C m) out)
  measuredResult := (measurable_trimResult C m).comp ((measurable_prepareTrim opening C m).sumElim measurable_id)

variable {factor : ℝ} {K : ℕ}
  (verified : opening.Correct factor ((K*n^3 : ℕ) : ℝ≥0∞))
  (population : 2 ≤ n) (factorPos : 0 < factor)
  (ratio : DrainParameters.residueCap n ^ m ≤ 1/(factor*(n : ℝ)^6))

include verified in
private theorem opening_finished {v : Fin n → Valuation} {bank : List (Cell n)}
    (valid : PositiveBank v bank) (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ)
    (finished : (opening.run bank).compile.stopped π tape j) :
    OpeningCertified factor (v := v) (bank := bank)
      (opening.result ((opening.run bank).decode ((opening.run bank).compile.state π tape j))) :=
  (verified.path v bank valid π tape j).2 finished

include verified population factorPos ratio in
theorem closedStage_path {v : Fin n → Valuation} {bank : List (Cell n)}
    (valid : PositiveBank v bank) (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let R := (closedStage opening C m).run bank
    let h := R.compile.state π tape j
    (∀ i x a, R.compile.command h = Instruction.ask (.inr (i,x,a)) → a.val ≤ (v i).mass x.val 1) ∧
    (R.compile.command h = Instruction.finish →
      BankStageCertified (v := v) (bank := bank) ((closedStage opening C m).result (R.decode h))) := by
  let M := opening.run bank
  let N := trimMachine C m (trimInit C m (BankEntry.emptyAwards n,none))
  let move := prepareTrim opening C m
  let mm := measurable_prepareTrim opening C m
  let R := M.thenMachine N move mm
  have machineEq : (closedStage opening C m).run bank = R := rfl
  dsimp only
  rw [machineEq]
  by_cases enters : ∃ k ≤ j, M.compile.stopped π tape k
  · obtain ⟨k,hk,done⟩ := enters
    obtain ⟨l,hl,first⟩ := M.compile.some_first_stop π tape done
    have ready := (M.compile.atFirstStop_iff π tape l).mp first
    have cert := opening_finished opening verified valid π tape l ready.1
    let h := M.compile.state π tape l
    let fresh := suffixTape l tape
    let steps := j-l
    have time : j = l+steps := by dsimp [steps]; omega
    have before := M.thenMachine_before N move mm π tape l ready.2
    have after := M.thenMachine_after N move mm π h (M.decode h) ready.1 before.2 fresh steps
    have state : R.compile.state π tape j = R.compile.continueFrom π h fresh steps := by
      rw [time, R.compile.state_add π tape l steps, before.1]
      rfl
    let S := trimMachine C m (trimInit C m (opening.result (M.decode h)))
    have command := M.thenMachine_after_command N move mm π tape l first fresh steps
    have tag : R.compile.command (R.compile.state π tape j) =
        S.compile.command (S.compile.state (π.withPrefix h) fresh steps) := by
      rw [state]
      exact command
    have proof := trim_path C m population cert factorPos ratio (π.withPrefix h) fresh steps
    constructor
    · intro i x a cut
      exact proof.1 i x a (tag.symm.trans cut)
    · intro stop
      have readout : rightState move (R.decode (R.compile.state π tape j)) =
          S.decode (S.compile.state (π.withPrefix h) fresh steps) := by
        rw [state]
        exact after.2.2
      change BankStageCertified (v := v) (bank := bank)
        (trimResult C m (rightState move (R.decode (R.compile.state π tape j))))
      rw [readout]
      exact proof.2 (tag.symm.trans stop)
  · have active (k : ℕ) (hk : k ≤ j) : ¬ M.compile.stopped π tape k := fun stop => enters ⟨k,hk,stop⟩
    have eq := M.thenMachine_before_command N move mm π tape j active
    exact ⟨fun i x a cut => (verified.path v bank valid π tape j).1 i x a (eq.symm.trans cut),
      fun stop => (active j le_rfl (eq.symm.trans stop)).elim⟩

include verified factorPos ratio in
theorem closedStage_correct
    (universal : ∀ (v : Fin n → Valuation) chart p (ready : IndependentReady v chart p),
      IndependentReady.Passes C p (ready.valid population)) :
    (closedStage opening C m).Correct ((((K+m*independentCost C)*n^3 : ℕ) : ℝ≥0∞)) := by
  constructor
  · intro v bank valid state reach i x a cut
    let M := (closedStage opening C m).run bank
    obtain ⟨h,legal,same⟩ := M.reachable_hasTrace reach
    obtain ⟨π,tape,stateEq⟩ := M.compile.legalTrace_executable legal
    have post := closedStage_path opening C m verified population factorPos ratio valid π tape h.1
    have tag : M.compile.command (M.compile.state π tape h.1) = Instruction.ask (.inr (i,x,a)) := by
      rw [stateEq]
      change (closedStage opening C m).machine.instruction (M.decode h) = _
      rwa [same]
    exact post.1 i x a tag
  · intro v bank valid state reach done
    let M := (closedStage opening C m).run bank
    obtain ⟨h,legal,same⟩ := M.reachable_hasTrace reach
    obtain ⟨π,tape,stateEq⟩ := M.compile.legalTrace_executable legal
    have post := closedStage_path opening C m verified population factorPos ratio valid π tape h.1
    have tag : M.compile.command (M.compile.state π tape h.1) = Instruction.finish := by
      rw [stateEq]
      change (closedStage opening C m).machine.instruction (M.decode h) = _
      rwa [same]
    have out := post.2 tag
    change BankStageCertified (v := v) (bank := bank)
      ((closedStage opening C m).result (M.decode (M.compile.state π tape h.1))) at out
    rw [stateEq,same] at out
    exact out
  · intro v bank valid π
    let M := opening.run bank
    let N := trimMachine C m (trimInit C m (BankEntry.emptyAwards n,none))
    let move := prepareTrim opening C m
    let mm := measurable_prepareTrim opening C m
    have first := verified.cost_bound v bank valid π
    have more (j : ℕ) (tape : RandomTape) (first : M.compile.state π tape j ∈ M.compile.atFirstStop j) :
        let h := M.compile.state π tape j
        let S := N.withInitial (move (M.decode h))
        (∀ᵐ fresh ∂tapeLaw, ∃ i, S.compile.stopped (π.withPrefix h) fresh i) ∧
        (∫⁻ fresh, S.compile.totalQueries (π.withPrefix h) fresh ∂tapeLaw) ≤
          ((m*independentCost C*n^3 : ℕ) : ℝ≥0∞) := by
      have cert := opening_finished opening verified valid π tape j
        ((M.compile.atFirstStop_iff π tape j).mp first).1
      exact trim_budget C m population cert (universal v) (π.withPrefix (M.compile.state π tape j))
    change (∀ᵐ tape ∂tapeLaw, ∃ j, (M.thenMachine N move mm).compile.stopped π tape j) ∧ _
    refine ⟨M.thenMachine_almostSure N move mm π first.1 (fun j t e => (more j t e).1),?_⟩
    refine (M.thenMachine_expected_le N move mm π first.1 (fun j t e => (more j t e).2)).trans
      ((add_le_add_left first.2 _).trans ?_)
    rw [← Nat.cast_add]
    exact_mod_cast (show K*n^3+m*independentCost C*n^3 ≤ (K+m*independentCost C)*n^3 by rw [Nat.add_mul])

end
end Cake.Cubic
