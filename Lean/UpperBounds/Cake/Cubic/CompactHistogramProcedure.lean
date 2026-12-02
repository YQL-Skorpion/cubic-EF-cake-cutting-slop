import Cake.Cubic.HistogramAcceptedTrial
import Cake.Cubic.CompactExitExecution
import Cake.Cubic.IndependentDrainController

/-! The finite compact trial is retried from the same histogram. Only its
first accepted physical packet is forwarded to the repair dispatcher. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market MeasureTheory Set TranscriptMachine HistogramProcedure
open DrainTrialInput
open scoped Classical ENNReal
noncomputable section

set_option synthInstance.maxSize 512

variable {n q : ℕ} [NeZero n] [NeZero (DrainParameters.blockCount n)]
variable {S : Type} [MeasurableSpace S]

local instance compactHistogramSides : MeasurableSpace (Finset (Fin n)) := ⊤
local instance compactHistogramParents : MeasurableSpace (Finset (Fin q)) := ⊤
local instance compactHistogramTags : MeasurableSpace (Finset ℕ) := ⊤

abbrev CompactOpeningTrial (n q : ℕ) (S : Type) [MeasurableSpace S] :=
  ReadoutTrial (I := Fin n) (P := Histogram n q) (S := S) (X := CompactExitBalanced n q)

def compactDefaultExit (n q : ℕ) : CompactExitBalanced n q :=
  ((⟨fun _ => [],fun _ => 0,fun _ _ => 0,fun _ => 0,fun _ _ => 0,∅⟩,⟨[],[]⟩),none)

def CompactAccepted (ref : Fin n) (cap : ℕ) (v : Fin n → Valuation) (bank : List (Cell n))
    (H : Histogram n q) (d : CompactExitBalanced n q) : Prop :=
  CompactExitBalanceCertified ref cap d.1 d.2 v ∧
    ∃ (m rounds B : ℕ) (stock : CompactStock H) (menu : CompactMenuRun H stock m rounds) (r : menu.Run),
      CompactExitCertificate menu r v bank B d.1

def compactFinalReadout (C : ℕ) (z : CompactExitBalanced n q × CompactRepairState n C) :
    OpeningData n :=
  (compactExitResult C z).getD (BankEntry.emptyAwards n,none)

theorem measurable_compactFinalReadout (C : ℕ) :
    Measurable (compactFinalReadout (n := n) (q := q) C) :=
  (measurable_option_getD _).comp (measurable_compactExitResult C)

def compactHistogramProcedure (A : CompactOpeningTrial n q S) (C : ℕ) : HistogramProcedure n q :=
  withAcceptedTrial A (compactExitRepairFamily C) (compactDefaultExit n q)
    (compactFinalReadout C) (measurable_compactFinalReadout C)

variable {ref : Fin n} {cap : ℕ} {on : Histogram n q → Prop}

theorem compactRepairContinuation (C : ℕ) (large : 2 ≤ n) (qExact : q = CompactParameters.parentCount n)
    (passing : MarketDrainsPass C) :
    AcceptedContinuation (compactExitRepairFamily C) (compactFinalReadout C) (ref := ref) (on := on)
      (factor := CompactParameters.residualFactor) (cost := ((independentCost C*n^3 : ℕ) : ℝ≥0∞))
      (CompactAccepted ref cap) := by
  let G := compactExitRepairFamily (n := n) (q := q) C
  have execution (d : CompactExitBalanced n q) {v : Fin n → Valuation} (π : ReplyPolicy v)
      (tape : RandomTape) (j : ℕ) :
      let M := G.machine d
      let L := G.specialize d
      let h := L.compile.state π tape j
      M.compile.state π tape j = h ∧ M.decode h = (d,L.decode h) ∧ M.compile.command h = L.compile.command h := by
    have e := G.machine_execution d π tape j
    refine ⟨e.1,e.2,?_⟩
    exact (congrArg G.action e.2).trans rfl
  constructor
  · intro v bank positive H hist yes d cert π
    obtain ⟨balanced,_,_,_,stock,menu,r,c⟩ := cert
    have cost := compactExitRepairOnly_budget c large qExact ref cap C balanced passing π
    refine ⟨?_,?_⟩
    · filter_upwards [cost.1] with tape ⟨j,done⟩
      have e := execution d π tape j
      refine ⟨j,?_⟩
      change (G.machine d).compile.command ((G.machine d).compile.state π tape j) = _
      rw [e.1,e.2.2]
      exact done
    · refine (lintegral_congr (fun tape => ?_)).le.trans (cost.2.trans ?_)
      · unfold RandomProtocol.totalQueries
        congr 1 with j
        have e := execution d π tape j
        change ((G.machine d).compile.command ((G.machine d).compile.state π tape j)).queryCharge = _
        rw [e.1,e.2.2]
      · exact_mod_cast (show independentPrepareCharge n + (8*C+708)*n^3 ≤ independentCost C*n^3 by
          rw [independentCost,Nat.add_mul (8234*16777216) (8*C+708) (n^3)]
          exact Nat.add_le_add_right (independentPrepareCharge_cubic (n := n)) _)
  · intro v bank positive H hist yes d cert π tape j
    obtain ⟨balanced,_,_,_,stock,menu,r,c⟩ := cert
    have proof := compactExitRepairOnly_path c large qExact ref cap C balanced π tape j
    have eq := execution d π tape j
    change (∀ i a z, (G.machine d).compile.command ((G.machine d).compile.state π tape j) =
      Instruction.ask (.inr (i,a,z)) → _) ∧
      ((G.machine d).compile.command ((G.machine d).compile.state π tape j) = Instruction.finish →
        OpeningCertified _ (v := v) (bank := bank) (compactFinalReadout C ((G.machine d).decode ((G.machine d).compile.state π tape j))))
    rw [eq.1,eq.2.2,eq.2.1]
    refine ⟨proof.1,fun done => ?_⟩
    obtain ⟨out,found,sound⟩ := proof.2 done
    unfold compactFinalReadout
    rw [found]
    exact sound

theorem compactHistogramProcedure_correct (A : CompactOpeningTrial n q S) (C L : ℕ) (large : 2 ≤ n)
    (qExact : q = CompactParameters.parentCount n) (passing : MarketDrainsPass C)
    (bounded : A.stepsPred+1 ≤ L*n^3)
    (verified : RetryInput A (ref := ref) (on := on) (CompactAccepted ref cap)) :
    (compactHistogramProcedure A C).LocalCorrect ref CompactParameters.residualFactor
      (((2*L+independentCost C)*n^3 : ℕ) : ℝ≥0∞) on := by
  have got := withAcceptedTrial_correct A (compactExitRepairFamily C) (compactDefaultExit n q)
    (compactFinalReadout C) (measurable_compactFinalReadout C) verified
    (compactRepairContinuation C large qExact passing (cap := cap) (on := on))
  constructor
  · intro v bank positive H hist yes π
    have cost := got.budget v bank positive H hist yes π
    refine ⟨cost.1,cost.2.trans ?_⟩
    rw [← Nat.cast_add]
    exact_mod_cast (show 2*(A.stepsPred+1)+independentCost C*n^3 ≤ (2*L+independentCost C)*n^3 by
      rw [Nat.add_mul,Nat.mul_assoc]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ bounded) _)
  · exact got.path

end
end Cake.Cubic
