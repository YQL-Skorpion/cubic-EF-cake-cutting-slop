import Cake.Cubic.CompactThroughCouponExecution
import Cake.Cubic.MachineComposeBounded
import Cake.Cubic.DrainCouponFeasible

/-! Every physical Cut in compact training and coupon purchase is feasible. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue Market MeasureTheory Cake.IntervalRW Set
open scoped Classical

noncomputable section

variable {n q m cap : ℕ} {v : Fin n → Valuation}

private theorem compactProposal_feasible (scale : Fin n → ℝ) (owner : Fin n) (threshold : Fin n → ℝ)
    (B : ℕ) (first : PricedGroup n) (rest : List (PricedGroup n)) (seed : UnitPoint) (target : ℝ)
    (firstSound : Sound v first) (restSound : ∀ g ∈ rest, Sound v g) :
    Feasible v (compactCouponProposal scale owner threshold B first rest seed target) := by
  unfold compactCouponProposal
  dsimp only
  split
  next guard =>
    apply (segmentedCoupon_feasible v owner first rest seed _ firstSound restSound guard.2.1).bind_all
    intro r
    cases r <;> exact .ret _
  next _ => exact .ret _

private theorem compactProposalList_feasible (scale : Fin n → ℝ) (owner : Fin n) (threshold : Fin n → ℝ)
    (B : ℕ) (groups : List (PricedGroup n)) (target : ℝ) (sound : ∀ g ∈ groups, Sound v g)
    (seeds : List (UnitPoint × UnitPoint)) :
    Feasible v (compactCycleProposals scale owner threshold B groups target seeds) := by
  induction seeds with
  | nil => exact .ret _
  | cons seed rest ih =>
    simp only [compactCycleProposals]
    apply Feasible.bind_all
    · unfold compactCycleProposal
      split
      next nonempty =>
        let index := weightedTag (compactCycleWeights owner groups) ⟨0, nonempty⟩ seed.1
        change Feasible v (match groups.rotate index.val with
          | [] => .ret none
          | first :: tail => (compactCouponProposal scale owner threshold B first tail seed.2 target).bind
              fun res => .ret (res.map fun a => CompactSelectedCoupon.mk first (tail[a.whole.length]?.getD []) a))
        cases ring : groups.rotate index.val with
        | nil => exact .ret _
        | cons first tail =>
          have stock (g : PricedGroup n) (hg : g ∈ first :: tail) : Sound v g :=
            sound g (List.mem_rotate.mp (ring.symm ▸ hg))
          exact (compactProposal_feasible scale owner threshold B first tail seed.2 target
            (stock first (by simp)) (fun g hg => stock g (List.mem_cons_of_mem _ hg))).bind_all _ (fun _ => .ret _)
      next _ => exact .ret _
    · rintro (_ | _)
      · exact ih
      · exact .ret _

private theorem compactCheckpoint_feasible (h : Fin n) (B : ℕ) (p : CompactCouponCheckpoint n q)
    (safe : CompactCheckpointSound v p) (seed : Fin (cap+cap) → UnitPoint) :
    Feasible v (compactCouponCheckpointStep h B (p,seed)) := by
  cases p with
  | none => exact .ret _
  | some input =>
    unfold compactCouponCheckpointStep compactCouponOwnerDialogue
    exact (compactProposalList_feasible input.1.scale h (input.1.threshold h) B input.2.2 (input.1.target h)
      (safe input rfl).2 _).bind_all _ (fun _ => .ret _)

private theorem carryCompactCenter_cuts (stock : Stock q n) (fallback : Fin q) (h : Fin n)
    (input : CompactTrainingLedger n q m) (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ)
    (sound : ∀ g, Sound v (stock g)) (i : Fin n) (x : UnitPoint) (a : RequestedValue)
    (cut : (carryCompactCenter stock fallback h input).compile.command
      ((carryCompactCenter stock fallback h input).compile.state π tape j) = Instruction.ask (.inr (i,x,a))) :
    a.val ≤ (v i).mass x.val 1 := by
  let M := carryCompactCenter stock fallback h input
  let N := groupedTrainingMachine (m := m) h fallback stock
  have same := (carryCompactCenter_same stock fallback h input π tape j).2
  change M.instruction (M.decode (M.compile.state π tape j)) = _ at cut
  rw [same] at cut
  apply seededMachine_cuts_feasible (borel_groupedTraining (m := m) h fallback) stock (fun _ _ => ∅) (fun _ => ∅)
    (fun seed => Feasible.gather (fun index => groupedSample_feasible v h fallback stock sound
      (fun g => total_nonneg v _ (sound g) h) (trainingPair seed index))) (N.compile.state_legalTrace π tape j)
  exact cut

private theorem compactFreshOwner_cuts (B : ℕ) (h : Fin n) (p : CompactCouponCheckpoint n q)
    (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) (safe : CompactCheckpointSound v p)
    (i : Fin n) (x : UnitPoint) (a : RequestedValue)
    (cut : (compactFreshOwnerMachine (cap := cap) h B p).compile.command
      ((compactFreshOwnerMachine (cap := cap) h B p).compile.state π tape j) = Instruction.ask (.inr (i,x,a))) :
    a.val ≤ (v i).mass x.val 1 := by
  let M := compactFreshOwnerMachine (cap := cap) h B p
  cases p with
  | none =>
    let K := compactFreshOwnerMachine (cap := cap) (q := q) h B none
    have init := (compactFreshOwner_none (cap := cap) (q := q) h B π tape).1
    change K.compile.command (K.compile.state π tape j) = _ at cut
    rw [K.compile.state_freeze π tape (Nat.zero_le j) init, init] at cut
    cases cut
  | some data =>
    let N := compactCouponCheckpointMachine (cap := cap) h B (some data)
    have same := compactFreshOwner_equiv (cap := cap) h B (some data) rfl π tape j
    dsimp only at same
    rw [same.2.1, same.1] at cut
    exact seededMachine_cuts_feasible (borel_compactCouponCheckpointStep (cap := cap) h B) (some data)
      (fun _ _ => ∅) (fun _ => ∅) (compactCheckpoint_feasible h B (some data) safe)
      (N.compile.state_legalTrace π tape j) cut

private abbrev CompactCutsAt {X : Type*} [MeasurableSpace X] (M : TranscriptMachine (Fin n) X)
    (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) : Prop :=
  ∀ i x a, M.compile.command (M.compile.state π tape j) = Instruction.ask (.inr (i,x,a)) →
    a.val ≤ (v i).mass x.val 1

set_option maxHeartbeats 2000000 in
private theorem compactTrainingSequence_cuts (stock : Stock q n) (fallback : Fin q) (scale : Fin n → ℝ)
    (rounds : ℕ) (centers : List (Fin n)) (input : CompactTrainingLedger n q m)
    (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) (sound : ∀ g, Sound v (stock g)) :
    CompactCutsAt (compactTrainingSequence stock fallback scale rounds centers input) π tape j := by
  induction centers generalizing input π tape j with
  | nil =>
    intro i x a cut
    nomatch cut
  | cons h cs ih =>
    let M := carryCompactCenter stock fallback h input
    let N := compactTrainingSequence stock fallback scale rounds cs input
    let move : CompactTrainingStage n q m → CompactSequenceState n q m cs :=
      compactSequenceInitial stock fallback cs ∘ completeCompactCenter stock fallback h rounds scale
    have measured := (measurable_compactSequenceInitial stock fallback cs).comp
      (measurable_completeCompactCenter (m := m) stock fallback h rounds scale)
    have path := M.thenMachine_path_post N move measured π (fun _ => True)
      (fun tape j => carryCompactCenter_cuts stock fallback h input π tape j sound) (by
        intro k tape _ fresh l
        let prior := M.compile.state π tape k
        let next := completeCompactCenter stock fallback h rounds scale (M.decode prior)
        have same : N.withInitial (move (M.decode prior)) = compactTrainingSequence stock fallback scale rounds cs next :=
          compactTrainingSequence_withInitial stock fallback scale rounds cs input next
        dsimp only
        rw [same]
        exact ⟨ih next (π.withPrefix prior) fresh l,fun _ => trivial⟩) tape j
    exact path.1

set_option maxHeartbeats 2300000 in
private theorem compactCouponSequence_cuts (B : ℕ) (cs : List (Fin n)) (p : CompactCouponCheckpoint n q)
    (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) (safe : CompactCheckpointSound v p) :
    CompactCutsAt (compactCouponSequence (cap := cap) B cs p) π tape j := by
  induction cs generalizing p π tape j with
  | nil =>
    intro i x a cut
    nomatch cut
  | cons h cs ih =>
    let M := compactFreshOwnerMachine (cap := cap) h B p
    let N := compactCouponSequence (cap := cap) B cs p
    let move : CompactCouponStage n q cap → CompactCouponSequenceState n q cap cs :=
      compactCouponEnter cs ∘ compactFreshOwnerRead h B
    have measured := (measurable_compactCouponEnter (cap := cap) cs).comp
      (measurable_compactFreshOwnerRead (q := q) (cap := cap) h B)
    have path := M.thenMachine_path_post N move measured π (fun _ => True)
      (fun tape j => compactFreshOwner_cuts (cap := cap) B h p π tape j safe) (by
        intro k tape first fresh l
        let prior := M.compile.state π tape k
        let next := compactFreshOwnerRead h B (M.decode prior)
        have same : N.withInitial (move (M.decode prior)) = compactCouponSequence (cap := cap) B cs next :=
          compactCouponSequence_withInitial B cs p next
        have late := compactFreshOwner_late (cap := cap) B h p π tape safe
        have stopped := (M.compile.atFirstStop_iff π tape k).mp first
        have bound : k ≤ compactCouponOwnerHorizon n cap := Nat.le_of_not_gt (fun h => stopped.2 _ h late.1)
        have freeze := M.compile.state_freeze π tape bound stopped.1
        have nextSafe : CompactCheckpointSound v next := by
          unfold next prior
          rw [← freeze]
          exact late.2
        dsimp only
        rw [same]
        exact ⟨ih next (π.withPrefix prior) fresh l nextSafe,fun _ => trivial⟩) tape j
    exact path.1

set_option maxHeartbeats 3000000 in
theorem compactThroughCoupon_path_cut [NeZero n] (H : ChartTable n (Fin q)) (S : CompactStock H)
    (irregular : List (PricedGroup n)) (irr : IrregularItemsPost v H (compactIrregular H).toList irregular)
    (pivot : Fin n) (fallback : Fin q) (rounds B : ℕ) (enough : B ≤ rounds)
    (sound : ∀ g, Sound v (H.cells g)) (hq : 0 < q)
    (fine : 1024 * ((rounds : ℝ) + 1) * (n : ℝ)^2 ≤ (q : ℝ))
    (π : ReplyPolicy v) (tape : RandomTape) (j : ℕ) :
    let W := compactThroughCouponMachine (m := m) (cap := cap) H S irregular pivot fallback rounds B
    ∀ i x a, W.compile.command (W.compile.state π tape j) = Instruction.ask (.inr (i,x,a)) →
      a.val ≤ (v i).mass x.val 1 := by
  let cs := List.finRange n
  let input := compactInitialLedger (m := m) H S
  let M := compactTrainingSequence H.cells fallback S.physicalScale rounds cs input
  let N := compactCouponSequence (q := q) (cap := cap) B cs none
  let move := compactTrainingToCoupons (m := m) (cap := cap) H S irregular pivot fallback rounds
  have measured := measurable_compactTrainingToCoupons (m := m) (cap := cap) H S irregular pivot fallback rounds
  have path := M.thenMachine_path_post N move measured π (fun _ => True)
    (fun tape j => compactTrainingSequence_cuts H.cells fallback S.physicalScale rounds cs input π tape j sound) (by
      intro k tape first fresh l
      let prior := M.compile.state π tape k
      have trained := compactTrainingSequence_stopped H.cells fallback S.physicalScale rounds cs input π tape sound
        (fun h g => total_nonneg v _ (sound g) h)
      have stopped := (M.compile.atFirstStop_iff π tape k).mp first
      have bound : k ≤ compactCenterHorizon n m * n := Nat.le_of_not_gt (fun h => stopped.2 _ h (by
        simpa only [cs,List.length_finRange] using trained))
      obtain ⟨data,legal,ready⟩ := compactTrainingToCoupons_checked H S irregular irr pivot fallback rounds B
        enough π tape sound hq fine k bound stopped.1 (cap := cap)
      let next := compactCouponCheckpoint H data
      have same : N.withInitial (move (M.decode prior)) = compactCouponSequence (cap := cap) B cs next := by
        change move (M.decode prior) = compactCouponEnter cs next at ready
        rw [ready]
        exact compactCouponSequence_withInitial B cs none next
      have nextSafe : CompactCheckpointSound v next := by
        intro p eq
        have packet := Option.some.inj (show some (data,([],data.live.toList.map H.cells)) = some p from eq)
        subst p
        refine ⟨legal.threshold_nonnegative,?_⟩
        intro g hg
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
        exact sound i
      dsimp only
      rw [same]
      exact ⟨compactCouponSequence_cuts (cap := cap) B cs next (π.withPrefix prior) fresh l nextSafe,
        fun _ => trivial⟩) tape j
  exact path.1

end
end Cake.Cubic
