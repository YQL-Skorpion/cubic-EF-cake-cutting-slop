import Cake.Cubic.CompactCouponSequenceExecution
import Cake.Cubic.DrainTrialAfterTrainingProbability

/-! Fresh stopping-time coupon trials have additive failure probability. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

variable {n q cap : ℕ} {v : Fin n → Valuation}

def compactFreshOwnerOutput (h : Fin n) (B : ℕ) (p : CompactCouponCheckpoint n q)
    (π : ReplyPolicy v) (tape : RandomTape) : CompactCouponCheckpoint n q :=
  let M := compactFreshOwnerMachine (cap := cap) h B p
  compactFreshOwnerRead h B (M.decode (M.compile.state π tape (compactCouponOwnerHorizon n cap)))

theorem compactFreshOwner_failure_le (h : Fin n) (B : ℕ) (data : CompactPreparedCoupons n q)
    (awarded : List (Fin n × CompactSelectedCoupon n)) (stock : List (PricedGroup n)) (π : ReplyPolicy v)
    (bad : Set (UnitPoint × UnitPoint)) (measured : MeasurableSet bad)
    (cover : ∀ seed, Dialogue.Checked v (fun result => result = none → seed ∈ bad) (2*(n+1))
      (compactCycleProposal data.scale h (data.threshold h) B stock seed (data.target h))) :
    tapeLaw {tape | compactFreshOwnerOutput (cap := cap) h B (some (data,(awarded,stock))) π tape = none} ≤
      (uniformUnit.prod uniformUnit) bad ^ cap := by
  let input : CompactCouponCheckpoint n q := some (data,(awarded,stock))
  let p : CompactCycleOwnerParams n := (stock,((data.scale,data.threshold h),data.target h))
  have checked (seed : Fin (cap+cap) → UnitPoint) : Dialogue.Checked v
      (fun result => result = none → ∀ u ∈ List.ofFn (trainingPair seed), u ∈ bad)
      (cap*(2*(n+1))) (compactCouponCheckpointStep h B (input,seed)) := by
    have read := compactCycleProposals_all_reject h B p bad cover (List.ofFn (trainingPair seed))
    rw [List.length_ofFn] at read
    unfold input compactCouponCheckpointStep compactCouponOwnerDialogue
    rw [← Nat.add_zero (cap*(2*(n+1)))]
    apply read.bind
    intro result works
    apply Dialogue.Checked.ret
    intro empty
    cases result with
    | none => exact works rfl
    | some coupon => simp at empty
  let all : Set (Fin cap → UnitPoint × UnitPoint) := Set.pi Set.univ (fun _ => bad)
  have mAll : MeasurableSet all := MeasurableSet.pi (Set.to_countable _) (fun _ _ => measured)
  calc
    _ ≤ tapeLaw (SeedMachine.tapePairs cap ⁻¹' all) := measure_mono (by
      intro tape fail j _
      have law := compactFreshOwner_checked h B input rfl π tape _ checked
      exact law.1 fail _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
    _ = _ := by
      rw [← Measure.map_apply (SeedMachine.measurable_tapePairs cap) mAll, SeedMachine.tapePairs_law]
      simp [all, Measure.pi_pi]

set_option maxHeartbeats 4000000 in
theorem compactCouponSequence_failure_le (B : ℕ) (data : CompactPreparedCoupons n q) (δ : ℝ≥0∞)
    (threshold : ∀ i j, 0 ≤ data.threshold i j)
    (admitted : List (Fin n) → List (PricedGroup n) → Prop)
    (advance : ∀ h cs stock out, admitted (h::cs) stock →
      CompactCyclePost v data.scale h (data.threshold h) B stock (data.target h) out → admitted cs out.segment.trailing)
    (perOwner : ∀ h cs stock, admitted (h::cs) stock → ∀ awards (π : ReplyPolicy v),
      tapeLaw {tape | compactFreshOwnerOutput (cap := cap) h B (some (data,(awards,stock))) π tape = none} ≤ δ)
    (cs : List (Fin n)) (stock : List (PricedGroup n)) (awards : List (Fin n × CompactSelectedCoupon n))
    (π : ReplyPolicy v) (safe : ∀ g ∈ stock, Sound v g) (ok : admitted cs stock) :
    tapeLaw {tape | compactCouponSequenceOutput (cap := cap) B cs (some (data,(awards,stock))) π tape = none} ≤
      cs.length * δ := by
  induction cs generalizing stock awards π with
  | nil =>
    have eq : {tape | compactCouponSequenceOutput (cap := cap) B [] (some (data,(awards,stock))) π tape = none} = ∅ := by
      ext tape
      change (some (data,(awards,stock)) = none) ↔ False
      simp
    rw [eq,measure_empty]
    simp
  | cons h cs ih =>
    let p : CompactCouponCheckpoint n q := some (data,(awards,stock))
    let M := compactFreshOwnerMachine (cap := cap) h B p
    let W := compactCouponSequence (cap := cap) B (h::cs) p
    let read := compactFreshOwnerRead (q := q) (cap := cap) h B
    let transfer := compactCouponEnter (cap := cap) cs ∘ read
    have measured : Measurable transfer := (measurable_compactCouponEnter cs).comp (measurable_compactFreshOwnerRead h B)
    let firstBad : Set RandomTape := {tape | compactFreshOwnerOutput (cap := cap) h B p π tape = none}
    let good : Set History := {hist | read (M.decode hist) ≠ none}
    let j := compactCouponOwnerHorizon n cap * cs.length
    let late : Set (History × RandomTape) := {z |
      compactCouponSequenceRead B (h::cs) (W.decode (W.compile.continueFrom π z.1 z.2 j)) = none}
    have goodM : MeasurableSet good := (DrainTrialInput.measurableSet_readout_none ((measurable_compactFreshOwnerRead h B).comp
      M.decode_measurable)).compl
    have lateM : MeasurableSet late := DrainTrialInput.measurableSet_readout_none
      ((measurable_compactCouponSequenceRead B (h::cs)).comp
        (W.decode_measurable.comp (W.compile.measurable_continueFrom π j)))
    have safeP : CompactCheckpointSound v p := by
      intro d hd
      have eq := Option.some.inj (show some (data,(awards,stock)) = some d from hd)
      subst d
      exact ⟨threshold,safe⟩
    have freeze (k : ℕ) (kle : k ≤ compactCouponOwnerHorizon n cap) (tape : RandomTape)
        (first : M.compile.state π tape k ∈ M.compile.atFirstStop k) :
        compactFreshOwnerOutput (cap := cap) h B p π tape = read (M.decode (M.compile.state π tape k)) := by
      unfold compactFreshOwnerOutput
      dsimp only
      exact congrArg (read ∘ M.decode) (M.compile.state_freeze π tape kle ((M.compile.atFirstStop_iff π tape k).mp first).1)
    have atSuffix (k : ℕ) (tape fresh : RandomTape)
        (first : M.compile.state π tape k ∈ M.compile.atFirstStop k) :
        let prior := M.compile.state π tape k
        (prior,fresh) ∈ late ↔ compactCouponSequenceOutput (cap := cap) B cs (read (M.decode prior))
          (π.withPrefix prior) fresh = none := by
      let prior := M.compile.state π tape k
      let N := compactCouponSequence (cap := cap) B cs p
      have atFirst := (M.compile.atFirstStop_iff π tape k).mp first
      have before := M.thenMachine_before N transfer measured π tape k atFirst.2
      have replay := M.thenMachine_after N transfer measured π prior _ atFirst.1 before.2 fresh j
      have new := compactCouponSequence_withInitial B cs p (read (M.decode prior)) (cap := cap)
      change N.withInitial (transfer (M.decode prior)) = _ at new
      dsimp only at replay ⊢
      rw [new] at replay
      have readEq (z : CompactCouponStage n q cap ⊕ CompactCouponSequenceState n q cap cs) :
          compactCouponSequenceRead B (h::cs) z =
            compactCouponSequenceRead B cs (TranscriptMachine.rightState transfer z) := by
        cases z <;> rfl
      change compactCouponSequenceRead B (h::cs) (W.decode (W.compile.continueFrom π prior fresh j)) = none ↔ _
      rw [readEq]
      exact iff_of_eq (congrArg (· = none) (congrArg (compactCouponSequenceRead B cs) replay.2.2))
    let failed : Set RandomTape := {tape | compactCouponSequenceOutput (cap := cap) B (h::cs) p π tape = none}
    have global := M.compile.handoff_failure_le π (compactCouponOwnerHorizon n cap) firstBad failed late lateM good goodM
      (q := cs.length * δ) (by
        intro tape fail
        by_cases a : tape ∈ firstBad
        · exact Or.inl a
        · obtain ⟨k,kle,first⟩ := M.compile.some_first_stop π tape (compactFreshOwner_late (cap := cap) B h p π tape safeP).1
          refine Or.inr ⟨k,kle,first,(atSuffix k tape (suffixTape k tape) first).mpr ?_⟩
          have eq := compactCouponSequenceOutput_cons B h cs p π tape safeP k kle first
          dsimp only at eq
          change _ = compactCouponSequenceOutput B cs (compactFreshOwnerOutput h B p π tape)
            (π.withPrefix (M.compile.state π tape k)) (suffixTape k tape) at eq
          rw [← freeze k kle tape first, ← eq]
          exact fail) (by
        intro k kle tape first pass
        let prior := M.compile.state π tape k
        have nonempty : read (M.decode prior) ≠ none := by
          rw [← freeze k kle tape first]
          exact pass
        cases rd : read (M.decode prior) with
        | none => exact (nonempty rd).elim
        | some after =>
          have owner := compactFreshOwner_success_checked (cap := cap) h B data awards stock safe (threshold h) π tape
          obtain ⟨coupon,rfl,cert⟩ := owner.1 after ((freeze k kle tape first).trans rd)
          rw [show Prod.mk prior ⁻¹' late =
            {fresh | compactCouponSequenceOutput (cap := cap) B cs (some (data,((h,coupon)::awards,coupon.segment.trailing)))
              (π.withPrefix prior) fresh = none} by
            ext fresh
            exact (atSuffix k tape fresh first).trans (by change (_ = none) ↔ (_ = none); rw [rd])]
          exact ih _ _ _ (fun g hg => safe g (cert.remaining g hg)) (advance h cs stock coupon ok cert)) (by
        intro k kle tape first
        change compactFreshOwnerOutput (cap := cap) h B p π tape ≠ none ↔ read (M.decode (M.compile.state π tape k)) ≠ none
        rw [freeze k kle tape first])
    change tapeLaw failed ≤ _
    refine global.trans ((add_le_add (perOwner h cs stock ok awards π) le_rfl).trans_eq ?_)
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]

end
end Cake.Cubic
