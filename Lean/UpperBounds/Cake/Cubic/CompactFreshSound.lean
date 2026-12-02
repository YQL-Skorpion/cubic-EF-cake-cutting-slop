import Cake.Cubic.CompactFreshExecution

/-! Exact physical result of the fresh compact equalizer. The checkpoint
records the value of the buffer, the purely numerical balance schedule,
and conservation of every additive interval content. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {k : ℕ} [NeZero k] {v : Fin k → Valuation}

def compactPlannedTotals (ref : Fin k) (residue : List (Cell k)) (γ : ℝ)
    (p : CompactProgress k) : Fin k → ℝ :=
  (executeReference (List.finRange k) (compactFreshTargets (total ref residue) γ) p.2.1
    (compactReferenceTotals ref p.1.2)).2

structure CompactProgress.Certified (v : Fin k → Valuation) (ref : Fin k) (residue : List (Cell k))
    (γ : ℝ) (p : CompactProgress k) : Prop where
  ready : p.Ready v ref (γ*total ref residue)
  content : ∀ (A : Type) [AddCommMonoid A] (w : Content A),
    w.cells (taggedCells (p.1.1.getD [])) + ∑ i, w.cells (taggedBinsPhysical p.1.2 i) = w.cells residue
  pendingFuel : p.1.1 = none → p.2.1 = k-1
  produced : ∀ buffer, p.1.1 = some buffer →
    total ref (taggedCells buffer) = γ*total ref residue ∧
      compactPlannedTotals ref residue γ p = compactFreshTargets (total ref residue) γ

def CompactCheckpoint.Certified (v : Fin k → Valuation) (ref : Fin k) (residue : List (Cell k))
    (γ : ℝ) (p : CompactCheckpoint k) : Prop := ∀ c ∈ p, c.Certified v ref residue γ

theorem compactPlannedTotals_initial (ref : Fin k) (residue : List (Cell k)) (γ : ℝ)
    (sound : Sound v residue) (p : CompactProgress k) (ready : p.Ready v ref (γ*total ref residue))
    (content : ∀ (A : Type) [AddCommMonoid A] (w : Content A),
      w.cells (taggedCells (p.1.1.getD [])) + ∑ i, w.cells (taggedBinsPhysical p.1.2 i) = w.cells residue)
    (fuel : p.2.1 = k-1) {buffer : TaggedParentChart k} (built : p.1.1 = some buffer)
    (exactBuffer : total ref (taggedCells buffer) = γ*total ref residue) :
    compactPlannedTotals ref residue γ p = compactFreshTargets (total ref residue) γ := by
  have covers (i : Fin k) : i ∈ List.finRange k := by simp
  have full := content ℝ (byValue (v ref))
  have bufferSound := TaggedParentChart.sound (ready.2.1 buffer (Option.mem_def.mpr built))
  rw [built, Option.getD_some, cells_actual bufferSound, cells_actual sound, exactBuffer] at full
  simp_rw [show ∀ i, (byValue (v ref)).cells (taggedBinsPhysical p.1.2 i) =
    compactReferenceTotals ref p.1.2 i from fun i => cells_actual (TaggedParentChart.sound (ready.1 i)) ref] at full
  have masses : (∑ i, compactReferenceTotals ref p.1.2 i) = ∑ i : Fin k, compactFreshTargets (total ref residue) γ i := by
    have pos : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
    simp only [compactFreshTargets, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (k : ℝ) * ((1-γ) / (k : ℝ) * total ref residue) = (1-γ)*total ref residue by field_simp]
    linarith only [full]
  unfold compactPlannedTotals
  rw [fuel]
  simpa only [Fintype.card_fin] using (executeReference_correct (List.finRange k)
    (compactFreshTargets (total ref residue) γ) (compactReferenceTotals ref p.1.2) covers masses).2.1

theorem compactFreshInitial_certified (out : CompactCouponBatch k) (ref : Fin k) (γ : ℝ) (cap : ℕ)
    {couponScale : Fin k → ℝ} {couponThreshold : Fin k → Fin k → ℝ} {B : ℕ} {target : Fin k → ℝ}
    {recipients : List (Fin k)} {stock : List (PricedGroup k)}
    (cert : CompactCouponBatchPost v couponScale couponThreshold B target recipients stock out)
    (ledger : ∀ j ∈ stock, Sound v j) (seeds : Fin out.parentFragments.length → UnitPoint) :
    (compactFreshInitial out ref γ cap seeds).Certified v ref out.residue γ := by
  have ready := compactFreshInitial_ready out ref γ cap cert ledger seeds
  unfold CompactCheckpoint.Certified compactFreshInitial at *
  dsimp only at *
  split
  next guard =>
    rw [if_pos guard] at ready
    intro p belongs
    have previous := ready p belongs
    have eq := Option.some.inj (Option.mem_def.mp belongs)
    subst p
    let p : CompactProgress k := ((if γ*total ref out.residue = 0 then some [] else none,out.taggedSeedBins k seeds),(k-1,cap))
    have history (A : Type) [AddCommMonoid A] (w : Content A) :
        w.cells (taggedCells (p.1.1.getD [])) + ∑ i, w.cells (taggedBinsPhysical p.1.2 i) = w.cells out.residue := by
      change w.cells (taggedCells ((if γ*total ref out.residue = 0 then some [] else none).getD [])) + _ = _
      split <;> simpa only [Option.getD_some, Option.getD_none, taggedCells, List.map_nil, Content.cells_nil, zero_add] using
        out.taggedSeedBins_conserves k seeds w
    refine ⟨previous,history,fun _ => rfl,?_⟩
    intro buffer built
    have bufferValue : total ref (taggedCells buffer) = γ*total ref out.residue := by
      change (if γ*total ref out.residue = 0 then some [] else none) = some buffer at built
      split at built
      next zero =>
        have eq := Option.some.inj built
        subst buffer
        simpa only [taggedCells,List.map_nil,total,List.sum_nil] using zero.symm
      next _ => contradiction
    exact ⟨bufferValue,compactPlannedTotals_initial ref out.residue γ cert.residue_sound p previous history rfl built bufferValue⟩
  next _ => simp

theorem compactCommitBuffer_content (p : CompactProgress k) (out : TaggedArcResult k) (cap : ℕ)
    (ref : Fin k) (amount start : ℝ) (legal : TaggedArcPost v ref start amount (p.1.2 0) out)
    {A : Type} [AddCommMonoid A] (w : Content A) :
    let next := commitCompactRound cap p out none
    w.cells (taggedCells (next.1.1.getD [])) + ∑ i, w.cells (taggedBinsPhysical next.1.2 i) =
      ∑ i, w.cells (taggedBinsPhysical p.1.2 i) := by
  let buffer : TaggedBufferSplit k := ⟨out.second.left,out.second.right⟩
  have exactBuffer : buffer.physical.Correct v ref (taggedCells (p.1.2 0)) amount :=
    ⟨legal.second.physical.1,legal.second.physical.2.1,(circularCut_value legal.physical).1,
      fun A _ w => circularCut_conserves legal.physical w⟩
  dsimp only [commitCompactRound, Option.getD_some]
  have update : Function.update p.1.2 (0 : Fin k) out.second.right = removeTaggedBuffer p.1.2 0 buffer := by
    funext i
    by_cases h : i = 0
    · subst i
      simp only [removeTaggedBuffer, Function.update_self, buffer]
    · simp [removeTaggedBuffer, Function.update, h]
  rw [update, removeTaggedBuffer_physical]
  exact removeBuffer_conserves (I := Fin k) (bins := taggedBinsPhysical p.1.2) (first := 0) exactBuffer w

theorem commitCompactRound_certified (ref : Fin k) (residue : List (Cell k)) (γ : ℝ) (cap : ℕ)
    (sound : Sound v residue) {p : CompactProgress k} (known : p.Certified v ref residue γ)
    {q : CompactArcPlan k} (plan : chooseCompactRound ref (compactFreshTargets (total ref residue) γ) p = some q)
    (seed : UnitPoint) (out : TaggedArcResult k)
    (valid : let pair := compactRoundChart ref (compactFreshTargets (total ref residue) γ) (γ * total ref residue) p q
      TaggedArcPost v ref (seed.val * total ref (taggedCells pair.1)) pair.2 pair.1 out) :
    (commitCompactRound cap p out q).Certified v ref residue γ := by
  let goal : Fin k → ℝ := compactFreshTargets (total ref residue) γ
  let amount : ℝ := γ*total ref residue
  have ready := commitCompactRound_ready ref goal amount cap known.ready plan seed out valid
  rcases q with _ | ⟨d,r⟩
  · let next := commitCompactRound cap p out none
    have missing : p.1.1 = none := by
      unfold chooseCompactRound at plan
      split at plan
      next absent => simpa using absent
      · split at plan
        · contradiction
        · cases h : referencePair (List.finRange k) (compactReferenceTotals ref p.1.2) (compactFreshTargets (total ref residue) γ) <;>
            simp [h] at plan
    have conserved (A : Type) [AddCommMonoid A] (w : Content A) :
        w.cells (taggedCells (next.1.1.getD [])) + ∑ i, w.cells (taggedBinsPhysical next.1.2 i) = w.cells residue := by
      have now := compactCommitBuffer_content p out cap ref amount _ valid w
      have old := known.content A w
      rw [missing] at old
      simp only [Option.getD_none, taggedCells, List.map_nil, Content.cells_nil, zero_add] at old
      exact now.trans old
    refine ⟨ready,conserved,?_,?_⟩
    · simp [commitCompactRound]
    · intro buffer formed
      change some out.second.left = some buffer at formed
      have eq := Option.some.inj formed
      subst buffer
      have exactBuffer := (circularCut_value valid.physical).1
      exact ⟨exactBuffer,compactPlannedTotals_initial ref residue γ sound next ready conserved
        (known.pendingFuel missing) rfl exactBuffer⟩
  · let next := commitCompactRound cap p out (some (d,r))
    have picked : p.1.1 ≠ none ∧ p.2.1 ≠ 0 ∧
        referencePair (List.finRange k) (compactReferenceTotals ref p.1.2) goal = some (d,r) := by
      unfold chooseCompactRound at plan
      split at plan
      · simp at plan
      next nonempty =>
        split at plan
        · contradiction
        next fuel =>
          have bufferExists : p.1.1 ≠ none := by
            intro h
            simp [h] at nonempty
          cases pair : referencePair (List.finRange k) (compactReferenceTotals ref p.1.2) goal with
          | none => simp [goal,pair] at plan
          | some chosen =>
            change (referencePair (List.finRange k) (compactReferenceTotals ref p.1.2) goal).map some = some (some (d,r)) at plan
            rw [pair] at plan
            exact ⟨bufferExists,fuel,congrArg some (by simpa using plan)⟩
    have signs := referencePair_sound picked.2.2
    have distinct : d ≠ r := fun h => by subst r; exact lt_asymm signs.1 signs.2
    have amounts := commitReferenceArc_amounts (bins := taggedBinsPhysical p.1.2) (d := d) (r := r)
      (target := goal) valid.physical signs.1 signs.2
    refine ⟨ready, ?_, fun h => (picked.1 h).elim, ?_⟩
    · intro A _ w
      have billed := commitReferenceArc_conserves (I := Fin k) (bins := taggedBinsPhysical p.1.2)
        (d := d) (r := r) valid.physical distinct w
      change w.cells (taggedCells (p.1.1.getD [])) + ∑ i,
        w.cells (taggedBinsPhysical (commitTaggedArc p.1.2 d r out) i) = w.cells residue
      rw [commitTaggedArc_physical, billed]
      exact known.content A w
    · intro buffer built
      obtain ⟨oldValue,balances⟩ := known.produced buffer built
      refine ⟨oldValue,?_⟩
      obtain ⟨fuel, step⟩ : ∃ fuel, p.2.1 = fuel+1 := ⟨p.2.1-1,by omega⟩
      have eq : compactReferenceTotals ref next.1.2 = referenceMove (compactReferenceTotals ref p.1.2) goal d r := by
        change (fun i => total ref (taggedBinsPhysical (commitTaggedArc p.1.2 d r out) i)) = _
        rw [commitTaggedArc_physical]
        exact amounts
      unfold compactPlannedTotals at balances ⊢
      change (executeReference (List.finRange k) goal (p.2.1-1) (compactReferenceTotals ref next.1.2)).2 = _
      change (executeReference (List.finRange k) goal p.2.1 (compactReferenceTotals ref p.1.2)).2 = _ at balances
      rw [step,executeReference,picked.2.2] at balances
      simpa only [eq,step,Nat.add_sub_cancel] using balances

theorem compactFreshRound_preserves (ref : Fin k) (residue : List (Cell k)) (γ : ℝ)
    (scale threshold : Fin k → ℝ) (cap : ℕ) (sound : Sound v residue) (nonnegative : 0 ≤ γ) (small : γ ≤ 1)
    {checkpoint : CompactCheckpoint k} (known : checkpoint.Certified v ref residue γ) (seed : UnitPoint) :
    Checked v (CompactCheckpoint.Certified v ref residue γ) (2*(k+1))
      (compactFreshRound ref scale threshold (compactFreshTargets (total ref residue) γ) (γ*total ref residue)
        cap (checkpoint,seed)) := by
  let goal : Fin k → ℝ := compactFreshTargets (total ref residue) γ
  let amount := γ*total ref residue
  rcases checkpoint with _ | p
  · exact .ret known
  unfold compactFreshRound
  dsimp only [Option.elim_some]
  cases plan : chooseCompactRound ref goal p with
  | none => exact .ret known
  | some q =>
    have knownP := known p (Option.mem_def.mpr rfl)
    have width : 0 ≤ total ref residue := total_nonneg v residue sound ref
    have targets : ∀ i, 0 ≤ goal i := fun _ => mul_nonneg (div_nonneg (sub_nonneg.mpr small) (by positivity)) width
    let C := compactRoundChart ref goal amount p q
    obtain ⟨source,lo,hi⟩ := compactRoundChart_ready ref goal amount targets (mul_nonneg nonnegative width) knownP.ready plan
    have startLo : 0 ≤ seed.val * total ref (taggedCells C.1) := mul_nonneg seed.property.1 (lo.trans hi)
    have startHi : seed.val * total ref (taggedCells C.1) ≤ total ref (taggedCells C.1) :=
      mul_le_of_le_one_left (lo.trans hi) seed.property.2
    have actual := taggedCircularChartCut_checked v ref _ C.2 C.1 source startLo startHi lo hi
    unfold compactProposal
    dsimp only [Option.elim_some]
    simpa only [Nat.add_zero] using actual.bind (n := 0)
      (fun out => .ret (if out.passes scale ref threshold then some (commitCompactRound cap p out q) else missCompactRound p))
      (p' := CompactCheckpoint.Certified v ref residue γ) (fun out verified => by
        apply Checked.ret
        split
        · intro next h
          have eq := Option.some.inj (Option.mem_def.mp h)
          subst next
          exact commitCompactRound_certified ref residue γ cap sound knownP plan seed out verified
        · unfold missCompactRound
          split
          · simp [CompactCheckpoint.Certified]
          · intro next h
            have eq := Option.some.inj (Option.mem_def.mp h)
            subst next
            exact ⟨knownP.ready,knownP.content,knownP.pendingFuel,knownP.produced⟩)

theorem compactFreshResult_certified (ref : Fin k) (residue : List (Cell k)) (γ : ℝ)
    {checkpoint : CompactCheckpoint k} (known : checkpoint.Certified v ref residue γ)
    {buffer : TaggedParentChart k} {bins : TaggedReferenceBins (Fin k) k}
    (success : compactFreshResult ref (compactFreshTargets (total ref residue) γ) checkpoint = some (buffer,bins)) :
    buffer.Correct v ∧ (∀ i, TaggedParentChart.Correct v (bins i)) ∧
      total ref (taggedCells buffer) = γ * total ref residue ∧
      (∀ i, total ref (taggedBinsPhysical bins i) = compactFreshTargets (total ref residue) γ i) ∧
      ∀ (A : Type) [AddCommMonoid A] (w : Content A),
        w.cells (taggedCells buffer) + ∑ i, w.cells (taggedBinsPhysical bins i) = w.cells residue := by
  let goal : Fin k → ℝ := compactFreshTargets (total ref residue) γ
  rcases checkpoint with _ | p
  · simp [compactFreshResult] at success
  have write := known p (Option.mem_def.mpr rfl)
  unfold compactFreshResult at success
  change (if (chooseCompactRound ref goal p).isNone then p.1.1.map (fun b => (b,p.1.2)) else none) = some (buffer,bins) at success
  split at success
  next done =>
    have finished : chooseCompactRound ref goal p = none := by simpa using done
    cases produced : p.1.1 with
    | none => simp [produced] at success
    | some b =>
      simp only [produced, Option.map_some, Option.some.injEq, Prod.mk.injEq] at success
      obtain ⟨rfl,rfl⟩ := success
      obtain ⟨bufferExact, balances⟩ := write.produced b produced
      have all : compactReferenceTotals ref p.1.2 = goal := by
        change (executeReference (List.finRange k) goal p.2.1 (compactReferenceTotals ref p.1.2)).2 = goal at balances
        have done' : (if p.2.1 = 0 then none else
            (referencePair (List.finRange k) (compactReferenceTotals ref p.1.2) goal).map some) = none := by
          simpa [chooseCompactRound,produced] using finished
        cases count : p.2.1 with
        | zero => simpa only [count, executeReference] using balances
        | succ m =>
          have pair : referencePair (List.finRange k) (compactReferenceTotals ref p.1.2) goal = none := by
            simpa [count] using done'
          simpa only [count, executeReference, pair] using balances
      exact ⟨write.ready.2.1 b (Option.mem_def.mpr produced),write.ready.1,bufferExact,fun i => congrFun all i,
        fun A _ w => by simpa only [produced,Option.getD_some] using write.content A w⟩
  next _ => contradiction

theorem compactFresh_readout_sound (out : CompactCouponBatch k) (ref : Fin k) (scale threshold : Fin k → ℝ) (γ : ℝ)
    (cap : ℕ) (render : CompactFreshOutput k → Allocation (Fin k)) (fallback : Allocation (Fin k))
    {couponScale : Fin k → ℝ} {couponThreshold : Fin k → Fin k → ℝ} {B : ℕ} {target : Fin k → ℝ}
    {recipients : List (Fin k)} {stock : List (PricedGroup k)}
    (cert : CompactCouponBatchPost v couponScale couponThreshold B target recipients stock out)
    (ledger : ∀ j ∈ stock, Sound v j) (nonnegative : 0 ≤ γ) (small : γ ≤ 1)
    (π : ReplyPolicy v) (tape : RandomTape) {buffer : TaggedParentChart k} {bins : TaggedReferenceBins (Fin k) k}
    (success : let M := compactFreshEqualizationMachine out ref scale threshold γ cap render fallback
      compactFreshReadout out ref scale threshold γ cap
        (M.decode (M.compile.state π tape (compactFreshHorizon out.parentFragments.length k cap))) = some (buffer,bins)) :
    buffer.Correct v ∧ (∀ i, TaggedParentChart.Correct v (bins i)) ∧
      total ref (taggedCells buffer) = γ * total ref out.residue ∧
      (∀ i, total ref (taggedBinsPhysical bins i) = compactFreshTargets (total ref out.residue) γ i) ∧
      ∀ (A : Type) [AddCommMonoid A] (w : Content A),
        w.cells (taggedCells buffer) + ∑ i, w.cells (taggedBinsPhysical bins i) = w.cells out.residue := by
  dsimp only [compactFreshHorizon] at success
  rw [(compactFreshAfterBins out ref scale threshold γ cap render fallback π tape ((k*cap)*(2*(k+1)+1))).2.2] at success
  apply compactFreshResult_certified ref out.residue γ _ success
  exact freshRoundsOutput_invariant (borel_compactFreshRound ref scale threshold _ _ cap) _ _ _ _ _ _ _
    (CompactCheckpoint.Certified v ref out.residue γ) (compactFreshInitial_certified out ref γ cap cert ledger _)
    (fun _ checked seed => compactFreshRound_preserves ref out.residue γ scale threshold cap cert.residue_sound nonnegative small checked seed)

end
end Cake.Cubic
