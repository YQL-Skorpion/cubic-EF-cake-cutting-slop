import Cake.Cubic.CompactExitProbability

/-! Accept a compact exit packet after the bounded equalizer, or
immediately for a large buffer fraction. A failed coupon or equalizer
returns an empty readout. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical Market MeasureTheory Set TranscriptMachine
open scoped Classical ENNReal
noncomputable section

variable {n q : ℕ} [NeZero n]

local instance compactAttemptTags (X : Type*) : MeasurableSpace (Finset X) := ⊤

def compactExitPacket (p : CompactCouponCheckpoint n q) : Option (CompactExitData n q) :=
  p.map fun x => (x.1, ⟨x.2.1.reverse,x.2.2⟩)

omit [NeZero n] in
theorem measurable_compactExitPacket : Measurable (compactExitPacket (n := n) (q := q)) := by
  let P := CompactPreparedCoupons n q × (List (Fin n × CompactSelectedCoupon n) × List (PricedGroup n))
  have packet : Measurable (fun p : P => (p.1, CompactCouponBatch.mk p.2.1.reverse p.2.2)) :=
    measurable_fst.prodMk (measurable_couponBatch_mk (measurable_list_reverse.comp measurable_snd.fst) measurable_snd.snd)
  exact (measurable_option_map_with (packet.comp measurable_snd)).comp
    ((measurable_const (a := ())).prodMk measurable_id)

def compactExitDefault (n q : ℕ) : CompactExitData n q :=
  (⟨fun _ => [],fun _ => 0,fun _ _ => 0,fun _ => 0,fun _ _ => 0,∅⟩, ⟨[],[]⟩)

def compactExitPacketOrDefault (p : CompactCouponCheckpoint n q) : CompactExitData n q :=
  (compactExitPacket p).getD (compactExitDefault n q)

omit [NeZero n] in
theorem measurable_compactExitPacketOrDefault : Measurable (compactExitPacketOrDefault (n := n) (q := q)) :=
  (measurable_option_getD (compactExitDefault n q)).comp measurable_compactExitPacket

def compactAttemptEqualizer (ref : Fin n) (cap : ℕ) :
    Family (Fin n) (CompactCouponCheckpoint n q) (CompactFreshState n cap) :=
  let next := (compactExitEqualizationFamily ref cap).precomposeParams (compactExitPacketOrDefault (q := q))
    measurable_compactExitPacketOrDefault
  { next with
    action := fun p => if p.1.isSome then next.action p else Instruction.finish
    actionMeasurable := next.actionMeasurable.ite
      ((measurable_option_isSome.comp measurable_fst) (measurableSet_singleton true)) measurable_const }

theorem specialize_compactAttemptEqualizer (ref : Fin n) (cap : ℕ) (p : CompactCouponCheckpoint n q)
    (present : p.isSome = true) : (compactAttemptEqualizer ref cap).specialize p =
      (compactExitEqualizationFamily ref cap).specialize (compactExitPacketOrDefault p) := by
  apply TranscriptMachine.ext_fields <;> try rfl
  funext s
  exact if_pos present

def compactAttemptEqualized (ref : Fin n) (cap : ℕ) (p : CompactCouponCheckpoint n q × CompactFreshState n cap) :
    Option (CompactExitBalanced n q) :=
  if p.1.isSome then
    let choice := compactExitBalancedReadout ref cap (compactExitPacketOrDefault p.1,p.2)
    if compactExitLarge choice.1 ∨ choice.2.isSome then some choice else none
  else none

theorem measurable_compactAttemptEqualized (ref : Fin n) (cap : ℕ) :
    Measurable (compactAttemptEqualized (q := q) ref cap) := by
  let P := CompactCouponCheckpoint n q × CompactFreshState n cap
  let choice (p : P) := compactExitBalancedReadout ref cap (compactExitPacketOrDefault p.1,p.2)
  have mc : Measurable choice := (measurable_compactExitBalancedReadout ref cap).comp
    ((measurable_compactExitPacketOrDefault.comp measurable_fst).prodMk measurable_snd)
  have trivialExit : MeasurableSet {p : P | compactExitLarge (choice p).1} := mc.fst measurableSet_compactExitLarge
  have shaped : MeasurableSet {p : P | (choice p).2.isSome = true} :=
    (measurable_option_isSome.comp mc.snd) (measurableSet_singleton true)
  have returned : Measurable (fun p : P => if compactExitLarge (choice p).1 ∨ (choice p).2.isSome then
      some (choice p) else none) := (measurable_option_some.comp mc).ite (trivialExit.union shaped) measurable_const
  exact returned.ite ((measurable_option_isSome.comp measurable_fst) (measurableSet_singleton true)) measurable_const

theorem compactAttemptEqualized_iff (ref : Fin n) (cap : ℕ) (p : CompactCouponCheckpoint n q)
    (present : p.isSome = true) (s : CompactFreshState n cap) (out : CompactExitBalanced n q) :
    let packet := compactExitPacketOrDefault p
    let run := compactExitBalancedReadout ref cap (packet,s)
    compactAttemptEqualized ref cap (p,s) = some out ↔ out = run ∧ (compactExitLarge packet ∨ run.2.isSome) := by
  unfold compactAttemptEqualized
  rw [if_pos present]
  dsimp only
  split
  next passes =>
    exact ⟨fun h => ⟨(Option.some.inj h).symm,passes⟩,fun h => congrArg some h.1.symm⟩
  next rejected =>
    constructor
    · intro h
      cases h
    · exact fun h => (rejected h.2).elim

theorem compactAttemptEqualizer_stops {v : Fin n → Valuation} (ref : Fin n) (cap L : ℕ) (p : CompactCouponCheckpoint n q)
    (size : (compactExitPacketOrDefault p).2.parentFragments.length ≤ L) (π : ReplyPolicy v) (tape : RandomTape) :
    ((compactAttemptEqualizer ref cap).specialize p).compile.stopped π tape (compactFreshHorizon L n cap) := by
  cases p with
  | none => rfl
  | some z =>
    rw [specialize_compactAttemptEqualizer ref cap (some z) rfl]
    have stop := compactExitEqualization_done (p := compactExitPacketOrDefault (some z)) ref cap π tape
    have within : compactFreshHorizon (compactExitPacketOrDefault (some z)).2.parentFragments.length n cap ≤
        compactFreshHorizon L n cap := Nat.add_le_add_right size _
    unfold RandomProtocol.stopped at stop ⊢
    rw [RandomProtocol.state_freeze _ π tape within stop]
    exact stop

theorem compactAttemptEqualizer_failure {m : ℕ} {v : Fin n → Valuation} {bank : List (Cell n)}
    {H : ChartTable n (Fin (CompactParameters.parentCount n))} {S : CompactStock H}
    {menu : CompactMenuRun H S m CompactParameters.rounds} {R : menu.Run}
    (ref : Fin n) (L : ℕ) (p : CompactCouponCheckpoint n (CompactParameters.parentCount n)) (present : p.isSome = true)
    (cert : CompactExitCertificate menu R v bank CompactParameters.touched (compactExitPacketOrDefault p))
    (hn : 2 ≤ n)
    (histogram : ∀ i, (∑ g, |H.numeric.raw i g - 1 / (CompactParameters.parentCount n : ℝ)|) / 2 ≤
      CompactParameters.histogramTolerance / (n : ℝ))
    {snapshot} (picked : (R.snapshots.find? (fun s => decide (s.center = ref))) = some snapshot)
    (trained : compactRecordPoints (menu.samples ref) ∉ compactMissedCenter v ref H.cells S.physicalScale
      snapshot.entering CompactParameters.rounds (ENNReal.ofReal CompactParameters.trainingTolerance))
    (size : (compactExitPacketOrDefault p).2.parentFragments.length ≤ L) (π : ReplyPolicy v) :
    let cap := CompactParameters.proposalCount n
    let E := (compactAttemptEqualizer ref cap).specialize p
    tapeLaw {tape | compactAttemptEqualized ref cap
      (p,E.decode (E.compile.state π tape (compactFreshHorizon L n cap))) = none} ≤ ENNReal.ofReal (1/50) := by
  let cap := CompactParameters.proposalCount n
  let data := compactExitPacketOrDefault p
  let E := (compactExitEqualizationFamily ref cap).specialize data
  let smallHorizon := compactFreshHorizon data.2.parentFragments.length n cap
  have certified := compactExitEqualization_failure cert hn histogram ref picked trained π
  dsimp only
  rw [specialize_compactAttemptEqualizer ref cap p present]
  have equation : {tape | compactAttemptEqualized ref cap
      (p,E.decode (E.compile.state π tape (compactFreshHorizon L n cap))) = none} =
      {tape | ¬ compactExitLarge data ∧ (compactExitBalancedReadout ref cap
        (data,E.decode (E.compile.state π tape smallHorizon))).2 = none} := by
    ext tape
    have within : smallHorizon ≤ compactFreshHorizon L n cap := Nat.add_le_add_right size _
    have done := compactExitEqualization_done (p := data) ref cap π tape
    change E.compile.stopped π tape smallHorizon at done
    let out := compactExitBalancedReadout ref cap (data,E.decode (E.compile.state π tape smallHorizon))
    simp only [Set.mem_setOf_eq, RandomProtocol.state_freeze E.compile π tape within done, compactAttemptEqualized, present, if_true]
    change (if compactExitLarge data ∨ out.2.isSome then some out else none) = none ↔
      ¬ compactExitLarge data ∧ out.2 = none
    by_cases large : compactExitLarge data
    · simp [large]
    · cases result : out.2 <;> simp [large,result]
  change tapeLaw {tape | compactAttemptEqualized ref cap
    (p,E.decode (E.compile.state π tape (compactFreshHorizon L n cap))) = none} ≤ _
  rw [equation]
  exact certified

theorem compactAttemptEqualizer_path [NeZero (DrainParameters.blockCount n)] {m B : ℕ} {v : Fin n → Valuation} {bank : List (Cell n)}
    {H : ChartTable n (Fin q)} {S : CompactStock H} {rounds : ℕ} {menu : CompactMenuRun H S m rounds} {R : menu.Run}
    (ref : Fin n) (cap : ℕ) (p : CompactCouponCheckpoint n q)
    (cert : p.isSome = true → CompactExitCertificate menu R v bank B (compactExitPacketOrDefault p))
    (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let E := (compactAttemptEqualizer ref cap).specialize p
    let state := E.decode (E.compile.state π tape j)
    (∀ i u a, E.compile.command (E.compile.state π tape j) = Instruction.ask (.inr (i,u,a)) →
      a.val ≤ (v i).mass u.val 1) ∧
    (E.compile.stopped π tape j → ∀ out, compactAttemptEqualized ref cap (p,state) = some out →
      CompactExitCertificate menu R v bank B out.1 ∧ CompactExitBalanceCertified ref cap out.1 out.2 v) := by
  cases p with
  | none =>
    dsimp only
    constructor
    · intro i u a ask
      change Instruction.finish = _ at ask
      cases ask
    · intro _ out hit
      simp [compactAttemptEqualized] at hit
  | some s =>
    have present : (some s : CompactCouponCheckpoint n q).isSome = true := rfl
    let data := compactExitPacketOrDefault (some s : CompactCouponCheckpoint n q)
    dsimp only
    rw [specialize_compactAttemptEqualizer ref cap (some s) present]
    constructor
    · intro i u a ask
      exact compactExitEqualization_cut (cert present) ref cap π tape j ask
    · intro finish out hit
      obtain ⟨same,accepted⟩ := (compactAttemptEqualized_iff ref cap (some s) present _ out).mp hit
      rw [same]
      exact ⟨cert present,compactExitBalanceCertified_of_stop ref cap π tape j finish accepted⟩

end
end Cake.Cubic
