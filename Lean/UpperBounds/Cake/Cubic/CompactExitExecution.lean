import Cake.Cubic.CompactExitRouting
import Cake.Cubic.CompactExitCertified

/-! Transfer the exact compact exit certificates through the two measured
machine stages. Successful readouts carry an opening certificate. -/
namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue Market MeasureTheory Set TranscriptMachine
open DrainTrialInput
open scoped Classical ENNReal BigOperators
noncomputable section

variable {n q m rounds B : ℕ} [NeZero n]
variable {v : Fin n → Valuation} {bank : List (Cell n)} {H : ChartTable n (Fin q)} {S : CompactStock H}
variable {menu : CompactMenuRun H S m rounds} {R : menu.Run} {p : CompactExitData n q}

local instance compactExecutionSide : MeasurableSpace (Finset (Fin n)) := ⊤
local instance compactExecutionTags : MeasurableSpace (Finset ℕ) := ⊤
set_option synthInstance.maxSize 512

private def noAwards (n : ℕ) : Allocation (Fin n) := fun _ => ∅

theorem compactExitGamma_nonnegative (cert : CompactExitCertificate menu R v bank B p) : 0 ≤ compactExitGamma p := by
  unfold compactExitGamma
  apply CompactParameters.bufferFraction_nonneg
  rw [menu.recordedMargin R p.1 cert.cross]
  exact div_nonneg R.maxHeight_nonneg (by positivity)

theorem compactExitGamma_small_one (small : ¬ compactExitLarge p) : compactExitGamma p ≤ 1 := by
  have kOne : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne n))
  exact (lt_of_not_ge small).le.trans ((div_le_one (by positivity)).mpr (by linarith only [kOne]))

theorem compactExitBalancedReadout_exact (ref : Fin n) (cap : ℕ) (s : CompactFreshState n cap) :
    (compactExitBalancedReadout (q := q) ref cap (p,s)).2 =
      compactFreshReadout p.2 ref p.1.scale (p.1.threshold ref) (compactExitGamma p) cap s :=
  compactEqualizationResult_exact cap p.2 ref p.1.scale (p.1.threshold ref) (compactExitGamma p) s

theorem compactExitEqualization_done (ref : Fin n) (cap : ℕ) (π : ReplyPolicy v) (tape : RandomTape) :
    let E := (compactExitEqualizationFamily ref cap).specialize p
    E.compile.stopped π tape (compactFreshHorizon p.2.parentFragments.length n cap) := by
  dsimp only
  by_cases large : compactExitLarge p
  · have done : ((compactExitEqualizationFamily ref cap).specialize p).compile.stopped π tape 0 := by
      change (if compactExitLarge p then _ else _) = Instruction.finish
      rw [if_pos large]
    unfold RandomProtocol.stopped at done ⊢
    rw [RandomProtocol.state_freeze _ π tape (Nat.zero_le _) done]
    exact done
  · rw [compactExitEqualization_small ref cap p large]
    exact compactFresh_stopped p.2 ref p.1.scale (p.1.threshold ref) (compactExitGamma p) cap _ _ π tape

theorem compactExitBalanced_atStop (ref : Fin n) (cap : ℕ) (π : ReplyPolicy v) (tape : RandomTape)
    (small : ¬ compactExitLarge p) (j : ℕ)
    (done : ((compactExitEqualizationFamily ref cap).specialize p).compile.stopped π tape j) :
    let E := (compactExitEqualizationFamily ref cap).specialize p
    let M := compactFreshEqualizationMachine p.2 ref p.1.scale (p.1.threshold ref) (compactExitGamma p) cap
      (fun _ => noAwards n) (noAwards n)
    (compactExitBalancedReadout ref cap (p,E.decode (E.compile.state π tape j))).2 =
      compactFreshReadout p.2 ref p.1.scale (p.1.threshold ref) (compactExitGamma p) cap
        (M.decode (M.compile.state π tape (compactFreshHorizon p.2.parentFragments.length n cap))) := by
  let E := (compactExitEqualizationFamily ref cap).specialize p
  let time := compactFreshHorizon p.2.parentFragments.length n cap
  have same : E.compile.state π tape j = E.compile.state π tape time := by
    rcases le_total j time with early | late
    · exact (E.compile.state_freeze π tape early done).symm
    · exact E.compile.state_freeze π tape late (compactExitEqualization_done ref cap π tape)
  dsimp only
  dsimp only [E,time] at same
  rw [same, compactExitBalancedReadout_exact, compactExitEqualization_small ref cap p small]
  rfl

theorem compactExitEqualization_cut (cert : CompactExitCertificate menu R v bank B p)
    (ref : Fin n) (cap : ℕ) (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ)
    {i : Fin n} {u : UnitPoint} {a : IntervalRW.RequestedValue}
    (asked : let E := (compactExitEqualizationFamily ref cap).specialize p
      E.compile.command (E.compile.state π tape j) = Instruction.ask (.inr (i,u,a))) :
    a.val ≤ (v i).mass u.val 1 := by
  by_cases large : compactExitLarge p
  · change (if compactExitLarge p then Instruction.finish else _) = _ at asked
    simp [large, Instruction.finish, Instruction.ask] at asked
  · dsimp only at asked
    rw [compactExitEqualization_small ref cap p large] at asked
    apply compactFresh_pathCut p.2 ref p.1.scale (p.1.threshold ref) (compactExitGamma p) cap _ _ π tape cert.bought
      (fun C hc => ?_) (compactExitGamma_nonnegative cert) (compactExitGamma_small_one large) asked
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hc
    exact cert.valid.1 g

theorem compactExitEqualization_queries (ref : Fin n) (cap : ℕ) (π : ReplyPolicy v) (tape : RandomTape) :
    ((compactExitEqualizationFamily ref cap).specialize p).compile.totalQueries π tape ≤ (n*cap*(2*(n+1)) : ℕ) := by
  by_cases large : compactExitLarge p
  · have zero : ((compactExitEqualizationFamily ref cap).specialize p).compile.totalQueries π tape = 0 := by
      unfold RandomProtocol.totalQueries
      calc
        _ = ∑' _ : ℕ, (0 : ℝ≥0∞) := by
          apply tsum_congr
          intro j
          change Instruction.queryCharge (if compactExitLarge p then Instruction.finish else _) = 0
          simp [large, Instruction.queryCharge, Instruction.finish]
        _ = _ := tsum_zero
    rw [zero]
    exact bot_le
  · rw [compactExitEqualization_small ref cap p large]
    exact compactFresh_queryBound p.2 ref p.1.scale (p.1.threshold ref) (compactExitGamma p) cap _ _ π tape

variable [NeZero (DrainParameters.blockCount n)]

theorem compactExit_display (cert : CompactExitCertificate menu R v bank B p)
    (hn : 2 ≤ n) (qExact : q = CompactParameters.parentCount n) (ref : Fin n) (cap C : ℕ)
    (π : ReplyPolicy v) (tape : RandomTape) (balanced : CompactFreshOutput n)
    (settled : ¬ compactExitLarge p →
      let M := compactFreshEqualizationMachine p.2 ref p.1.scale (p.1.threshold ref) (compactExitGamma p)
        cap (fun _ => noAwards n) (noAwards n)
      compactFreshReadout p.2 ref p.1.scale (p.1.threshold ref) (compactExitGamma p) cap
        (M.decode (M.compile.state π tape (compactFreshHorizon p.2.parentFragments.length n cap))) = balanced)
    (s : CompactRepairState n C)
    (tail : ∀ buffer bins, balanced = some (buffer,bins) → compactExitUsesRepair (p,balanced) →
      ∃ market repaired, IndependentReady v (taggedCells buffer) market ∧
        compactRepairOutput C (compactExitRepairInput (p,balanced)) s = (market,some repaired) ∧
        DrainOutputCertified (D := (compactRepairPack ((taggedBinsPhysical bins,taggedCells buffer),market)).1)
          (v := v) repaired ∧
        ∀ i, total i repaired.2 ≤ DrainParameters.residueCap n * total i (taggedCells buffer))
    (out : OpeningData n) (reported : compactExitResult C ((p,balanced),s) = some out) :
    OpeningCertified CompactParameters.residualFactor (v := v) (bank := bank) out := by
  unfold compactExitResult compactExitResultData at reported
  by_cases large : compactExitLarge p
  · simp only [if_pos large, Option.some.injEq] at reported
    rw [← reported]
    exact cert.large_opening hn large
  rw [if_neg large] at reported
  rcases balanced with _ | ⟨buffer,bins⟩
  · simp at reported
  · simp only [Option.bind_some] at reported
    have finished := settled large
    by_cases zero : compactRecordedMargin p.1 = 0
    · simp only [if_pos zero, Option.some.injEq] at reported
      rw [← reported]
      exact cert.zero_opening zero ref cap (fun _ => noAwards n) (noAwards n) π tape finished
    · have active : compactExitUsesRepair (p,some (buffer,bins)) := ⟨large,zero,rfl⟩
      obtain ⟨market,repaired,ready,eq,paid,shrink⟩ := tail buffer bins rfl active
      rw [if_neg zero, eq] at reported
      simp only [Option.map_some, Option.some.injEq] at reported
      rw [← reported]
      exact cert.small_opening hn qExact zero large ref cap (fun _ => noAwards n) (noAwards n) π tape finished
        ready repaired paid shrink

def CompactExitBalanceCertified (ref : Fin n) (cap : ℕ) (p : CompactExitData n q)
    (balanced : CompactFreshOutput n) (v : Fin n → Valuation) : Prop :=
  compactExitLarge p ∨ ∃ (π : ReplyPolicy v) (tape : RandomTape)
    (buffer : TaggedParentChart n) (bins : TaggedReferenceBins (Fin n) n),
    balanced = some (buffer,bins) ∧
      let M := compactFreshEqualizationMachine p.2 ref p.1.scale (p.1.threshold ref) (compactExitGamma p) cap (fun _ => noAwards n) (noAwards n)
      compactFreshReadout p.2 ref p.1.scale (p.1.threshold ref) (compactExitGamma p) cap
        (M.decode (M.compile.state π tape (compactFreshHorizon p.2.parentFragments.length n cap))) = balanced

theorem compactExitBalanceCertified_of_stop (ref : Fin n) (cap : ℕ) (π : ReplyPolicy v) (tape : RandomTape)
    (j : ℕ) (done : ((compactExitEqualizationFamily ref cap).specialize p).compile.stopped π tape j)
    (accepted : compactExitLarge p ∨ (compactExitBalancedReadout ref cap (p,
      ((compactExitEqualizationFamily ref cap).specialize p).decode
        (((compactExitEqualizationFamily ref cap).specialize p).compile.state π tape j))).2.isSome) :
    CompactExitBalanceCertified (n := n) (q := q) ref cap p
      (compactExitBalancedReadout ref cap (p,((compactExitEqualizationFamily ref cap).specialize p).decode
        (((compactExitEqualizationFamily ref cap).specialize p).compile.state π tape j))).2 v := by
  by_cases large : compactExitLarge p
  · exact Or.inl large
  · have success := accepted.resolve_left large
    obtain ⟨⟨buffer,bins⟩, found⟩ := Option.isSome_iff_exists.mp success
    exact Or.inr ⟨π,tape,buffer,bins,found,(compactExitBalanced_atStop ref cap π tape large j done).symm⟩

set_option maxHeartbeats 1000000 in
theorem compactExitRepairInput_good (cert : CompactExitCertificate menu R v bank B p) (hn : 2 ≤ n)
    (qExact : q = CompactParameters.parentCount n) (ref : Fin n) (cap : ℕ) {balanced : CompactFreshOutput n}
    (verified : CompactExitBalanceCertified ref cap p balanced v) (active : compactExitUsesRepair (p,balanced)) :
    (compactExitRepairInput (p,balanced)).Good v := by
  obtain ⟨π,tape,buffer,bins,which,success⟩ := verified.resolve_left active.1
  let height := cert.height_positive active.2.1
  let split := cert.bilateral height
  have numeric : ((8 * (q : ℝ) + 28 * n) * R.maxHeight) / (3 / 32) ≤
      CompactParameters.comparisonMultiplier n * split.margin := by
    rw [cert.bilateral_margin height, menu.recordedMargin R p.1 cert.cross]
    have num : (q : ℝ) = (CompactParameters.parentCount n : ℝ) := by exact_mod_cast qExact
    rw [show 8 * (q : ℝ) + 28 * n = 8 * (CompactParameters.parentCount n : ℝ) + 28 * n by linarith only [num]]
    exact (CompactParameters.comparison_bounds hn R.maxHeight_nonneg).1
  have low := compactExitGamma_nonnegative cert
  have high := compactExitGamma_small_one active.1
  rw [cert.gamma_eq height] at low high
  dsimp only at success
  rw [cert.gamma_eq height, cert.prepared.scale_eq, cert.threshold, which] at success
  let equalized := menu.freshEqualizedResidue R cert.batch cert.valid (fun i => (cert.scaleBounds i).1)
    split.allocation (cert.bilateral_residue height) ref (CompactParameters.bufferFraction n split.margin) cap
    low high (fun _ => noAwards n) (noAwards n) π tape success numeric
  have good := equalized.compactRepairInput_good hn split
  unfold compactExitRepairInput
  rw [which]
  exact good

theorem compactExitRepairOnly_path (cert : CompactExitCertificate menu R v bank B p) (hn : 2 ≤ n)
    (qExact : q = CompactParameters.parentCount n) (ref : Fin n) (cap C : ℕ) {balanced : CompactFreshOutput n}
    (verified : CompactExitBalanceCertified ref cap p balanced v) (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let d : CompactExitBalanced n q := (p,balanced)
    let M := (compactExitRepairFamily C).specialize d
    let h := M.compile.state π tape j
    (∀ i u a, M.compile.command h = Instruction.ask (.inr (i,u,a)) → a.val ≤ (v i).mass u.val 1) ∧
      (M.compile.command h = Instruction.finish → ∃ out, compactExitResult C (d,M.decode h) = some out ∧
        OpeningCertified CompactParameters.residualFactor (v := v) (bank := bank) out) := by
  let d : CompactExitBalanced n q := (p,balanced)
  dsimp only
  by_cases active : compactExitUsesRepair d
  · have good := compactExitRepairInput_good cert hn qExact ref cap verified active
    have same := compactExitRepairFamily_active C d active
    have certified := compactRepair_path good hn C π tape j
    dsimp only at certified
    rw [same]
    refine ⟨certified.1,?_⟩
    intro done
    obtain ⟨market,repaired,entry,eq,checked,contracted⟩ := certified.2 done
    obtain ⟨eqPolicy,eqTape,buffer,bins,which,success⟩ := verified.resolve_left active.1
    have old : compactExitRepairInput (p,balanced) = (taggedBinsPhysical bins,taggedCells buffer) := by
      unfold compactExitRepairInput
      simp [which]
    rw [old] at entry checked contracted
    rw [which] at eq
    refine ⟨compactOpeningRepaired p repaired, ?_, ?_⟩
    · unfold compactExitResult compactExitResultData
      simp only [d, if_neg active.1, which, Option.bind_some, if_neg active.2.1, eq, Option.map_some]
    · exact cert.small_opening hn qExact active.2.1 active.1 ref cap (fun _ => noAwards n) (noAwards n) eqPolicy eqTape
        (success.trans which) entry repaired checked contracted
  · refine ⟨?_,fun _ => ?_⟩
    · intro i u a asked
      change (if compactExitUsesRepair d then _ else Instruction.finish) = _ at asked
      simp [active, Instruction.finish, Instruction.ask] at asked
    · by_cases large : compactExitLarge p
      · exact ⟨compactOpeningLarge p, by simp [compactExitResult, compactExitResultData, large], cert.large_opening hn large⟩
      · obtain ⟨eqPolicy,eqTape,buffer,bins,which,success⟩ := verified.resolve_left large
        have zero : compactRecordedMargin p.1 = 0 := by
          by_contra! notZero
          apply active
          exact ⟨large,notZero,by simp [d, which]⟩
        exact ⟨compactOpeningZero p bins, by simp [compactExitResult, compactExitResultData, large, which, zero],
          cert.zero_opening zero ref cap (fun _ => noAwards n) (noAwards n) eqPolicy eqTape (success.trans which)⟩

theorem compactExitRepairOnly_budget (cert : CompactExitCertificate menu R v bank B p) (hn : 2 ≤ n)
    (qExact : q = CompactParameters.parentCount n) (ref : Fin n) (cap C : ℕ) {balanced : CompactFreshOutput n}
    (verified : CompactExitBalanceCertified ref cap p balanced v) (passes : MarketDrainsPass C) (π : ReplyPolicy v) :
    let M := (compactExitRepairFamily C).specialize (p,balanced)
    (∀ᵐ tape ∂tapeLaw, ∃ j : ℕ, M.compile.stopped π tape j) ∧
      (∫⁻ tape, M.compile.totalQueries π tape ∂tapeLaw) ≤ ((independentPrepareCharge n + (8*C+708)*n^3 : ℕ) : ℝ≥0∞) := by
  by_cases active : compactExitUsesRepair (p,balanced)
  · dsimp only
    rw [compactExitRepairFamily_active C (p,balanced) active]
    exact compactRepair_budget (compactExitRepairInput_good cert hn qExact ref cap verified active) hn C passes π
  · let M := (compactExitRepairFamily C).specialize (p,balanced)
    have finished (tape : RandomTape) : M.compile.stopped π tape 0 := by
      change (if compactExitUsesRepair (p,balanced) then _ else Instruction.finish) = Instruction.finish
      rw [if_neg active]
    have zero (tape : RandomTape) : M.compile.totalQueries π tape = 0 := by
      unfold RandomProtocol.totalQueries
      calc
        _ = ∑' _ : ℕ, (0 : ℝ≥0∞) := by
          apply tsum_congr
          intro j
          rw [RandomProtocol.state_freeze _ π tape (Nat.zero_le _) (finished tape)]
          change Instruction.queryCharge (if compactExitUsesRepair (p,balanced) then _ else Instruction.finish) = 0
          simp [active, Instruction.queryCharge, Instruction.finish]
        _ = _ := tsum_zero
    refine ⟨Filter.Eventually.of_forall fun tape => ⟨0,finished tape⟩,?_⟩
    change (∫⁻ tape, M.compile.totalQueries π tape ∂tapeLaw) ≤ _
    simp only [zero, lintegral_zero]
    exact bot_le


end
end Cake.Cubic
