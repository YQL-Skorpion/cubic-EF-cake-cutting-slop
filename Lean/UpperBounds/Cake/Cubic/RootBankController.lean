import Cake.Cubic.BankRecursionCorrect
import Cake.Cubic.RootLedger
import Cake.Cubic.SeededDialogueSafety
import Batteries.Tactic.OpenPrivate

/-! The root uses the recorded total values to dispatch to the positive
rows. On the all-zero profile the allocation is computed immediately. -/

namespace Cake.Cubic.RootLedger

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set Finset
open scoped Classical ENNReal
noncomputable section

open private readWhole from Cake.NearCubic.Initial

variable {n : ℕ}

def rootData (n : ℕ) (_ : Unit × (Fin 0 → UnitPoint)) := Initial.rootRead n

theorem borel_rootData : BorelFamily (rootData n) := borel_rootRead.comp measurable_fst

def lead : TranscriptMachine (Fin n) (SeededState 0 Unit) :=
  seededMachine borel_rootData () (fun _ _ => ∅) (fun _ => ∅)

def readTotals (state : SeededState 0 Unit) : Fin n → ℝ :=
  SeededState.output (rootData n) () (fun _ => 0) state

theorem measurable_readTotals : Measurable (readTotals (n := n)) :=
  ((measurable_id.sumElim measurable_const).comp (ReplayState.measurable_observation borel_rootData)).comp
    (SeededState.measurable_replay ())

theorem lead_checked {v : Fin n → Valuation} (π : ReplyPolicy v) (tape : RandomTape) :
    (lead (n := n)).compile.stopped π tape n ∧
    ∀ j, readTotals ((lead (n := n)).decode ((lead (n := n)).compile.state π tape n)) j = (v j).mass 0 1 := by
  have result := seededOutput_checked (m := 0) borel_rootData () (fun _ _ => ∅) (fun _ => ∅) π
    (fun _ => 0) tape (fun _ => Initial.rootRead_checked v)
  exact ⟨by simpa only [Nat.zero_add, lead] using result.2, by simpa [readTotals, lead, seededOutput] using result.1⟩

theorem lead_charge {v : Fin n → Valuation} (π : ReplyPolicy v) (tape : RandomTape) :
    (lead (n := n)).compile.totalQueries π tape ≤ (n : ℝ≥0∞) :=
  seededMachine_totalQueries_le borel_rootData () (fun _ _ => ∅) (fun _ => ∅) π tape
    (by simpa only [Nat.zero_add, lead] using (lead_checked π tape).1)

theorem lead_feasible {v : Fin n → Valuation} {h : History}
    (past : (lead (n := n)).compile.LegalTrace v h)
    {i : Fin n} {x : UnitPoint} {a : IntervalRW.RequestedValue}
    (request : (lead (n := n)).compile.command h = Instruction.ask (.inr (i,x,a))) :
    a.val ≤ (v i).mass x.val 1 := by
  apply seededMachine_cuts_feasible borel_rootData () (fun _ _ => ∅) (fun _ => ∅) ?_ past request
  intro _
  unfold rootData Initial.rootRead
  apply Dialogue.Feasible.gather
  intro i
  unfold readWhole
  apply Dialogue.Feasible.ask
  · trivial
  · intro r _
    cases r <;> exact .ret _

def zeroAwards (owner : Fin n) (values : Fin n → ℝ) : BankAwards n :=
  fun i => if i = owner then fromTotals values else []

def task (owner : Fin n) (values : Fin n → ℝ) : BankTask n :=
  if (activeSet values).Nonempty then .work (activeNames values)
    (AgentChart.restrict (activeNames values) (fromTotals values))
  else .archive (zeroAwards owner values)

theorem rootTask_population (owner : Fin n) (values : Fin n → ℝ) : (task owner values).population ≤ n := by
  unfold task
  split
  · simpa only [BankTask.population, Fintype.card_fin] using Finset.card_le_univ (activeSet values)
  · exact Nat.zero_le n

theorem rootTask_valid {v : Fin n → Valuation} (owner : Fin n) (values : Fin n → ℝ)
    (recorded : ∀ i, values i = (v i).mass 0 1) : (task owner values).Valid v := by
  unfold task
  split
  next active =>
    refine ⟨Finset.card_pos.mpr active, AgentChart.restrict_sound _ (fromTotals_sound recorded), ?_, ?_⟩
    · intro j
      rw [AgentChart.restrict_total]
      have inside : activeNames values j ∈ Set.range (activeNames values) := Set.mem_range_self j
      rw [activeNames_range] at inside
      change 0 < values (activeNames values j) at inside
      change 0 < values (activeNames values j) + 0
      simpa only [add_zero] using inside
    · intro x
      rw [AgentChart.restrict_content]
      exact fromTotals_sparse values x
  next => trivial

theorem rootTask_output {v : Fin n → Valuation} (owner : Fin n) (values : Fin n → ℝ)
    (recorded : ∀ i, values i = (v i).mass 0 1) (awards : BankAwards n)
    (checked : (task owner values).Output v awards) :
    Complete (renderLedger awards) ∧ IsEnvyFree v (renderLedger awards) := by
  unfold task at checked
  split at checked
  next =>
    obtain ⟨A,eq⟩ := checked
    rw [eq]
    exact (foldPositive recorded A).complete_on_unit (fromTotals_covers values)
  next empty =>
    change awards = zeroAwards owner values at checked
    rw [checked]
    have massZero (i : Fin n) : (v i).mass 0 1 = 0 := by
      have impossible : ¬0 < values i := by
        intro pos
        have image : i ∈ Set.range (activeNames values) := by
          rw [activeNames_range]
          exact pos
        obtain ⟨j,rfl⟩ := image
        exact empty (Finset.card_pos.mp (Nat.zero_lt_of_lt j.isLt))
      exact le_antisymm (recorded i ▸ le_of_not_gt impossible) ((v i).mass_nonneg ..)
    let done : FairBankAllocation v (fromTotals values) :=
      ⟨zeroAwards owner values, fun x => by
        rw [Finset.sum_eq_single owner]
        · simp [zeroAwards]
        · intro b _ ne
          simp [zeroAwards,ne]
        · simp,
        fun i j => by
          have val (k : Fin n) : (byValue (v i)).cells (zeroAwards owner values k) = 0 := by
            by_cases same : k = owner
            · rw [zeroAwards, if_pos same, cells_actual (fromTotals_sound recorded), fromTotals]
              simp [total, recorded, massZero]
            · simp [zeroAwards,same]
          simp only [val,le_rfl]⟩
    exact done.complete_on_unit (fromTotals_covers values)

theorem measurable_fromTotals : Measurable (fromTotals (n := n)) :=
  measurable_list_cons.comp ((measurable_cell_mk (measurable_const (a := wholeInterval)) measurable_id).prodMk
    measurable_const)

def entry (stages : ∀ k, BankStage k) (owner : Fin n) (values : Fin n → ℝ) : BankEntry stages n :=
  (task owner values).entry stages

theorem measurable_entry (stages : ∀ k, BankStage k) (owner : Fin n) :
    Measurable (entry stages owner) := by
  let select (s : Finset (Fin n)) := s.orderEmbOfFin rfl |>.toEmbedding
  let dispatch (p : Finset (Fin n) × (Fin n → ℝ)) : BankEntry stages n :=
    if p.1.Nonempty then BankEntry.enter (select p.1) (AgentChart.restrict (select p.1) (fromTotals p.2))
    else .inl (zeroAwards owner p.2)
  have measured : Measurable dispatch := by
    apply measurable_from_prod_countable_right
    intro s
    by_cases present : s.Nonempty
    · simp only [dispatch, if_pos present]
      change Measurable (BankEntry.enter (stages := stages) (select s) ∘
        (AgentChart.restrict (select s) ∘ fromTotals))
      exact (BankEntry.measurable_enter (stages := stages) (select s)).comp
        ((AgentChart.measurable_restrict (select s)).comp measurable_fromTotals)
    · have empty : Measurable (zeroAwards owner) := measurable_pi_lambda _ fun i => by
        by_cases eq : i = owner
        · simpa only [zeroAwards, if_pos eq] using measurable_fromTotals (n := n)
        · simp only [zeroAwards, if_neg eq]
          exact measurable_const
      simp only [dispatch, if_neg present]
      change Measurable ((Sum.inl : BankAwards n → BankEntry stages n) ∘ zeroAwards owner)
      exact measurable_inl.comp empty
  convert measured.comp (measurable_activeSet.prodMk measurable_id) using 1
  funext values
  unfold entry task dispatch activeNames
  by_cases h : (activeSet values).Nonempty <;> simp only [h, if_pos, if_neg, Function.comp_apply, id_eq] <;> rfl

def rootProtocol (stages : ∀ k, BankStage k) (owner : Fin n) : RandomProtocol (Fin n) :=
  let tail := bankRecMachine stages n n (.inl (BankEntry.emptyAwards n))
  let handoff := fun s : SeededState 0 Unit => bankRecInitial stages n n (entry stages owner (readTotals s))
  have hm : Measurable handoff :=
    (measurable_bankRecInitial stages n n).comp ((measurable_entry stages owner).comp measurable_readTotals)
  (lead.thenMachine tail handoff hm).compile

private theorem lead_recorded_at {v : Fin n → Valuation} (π : ReplyPolicy v) (tape : RandomTape)
    (j : ℕ) (stops : (lead (n := n)).compile.stopped π tape j) :
    ∀ i, readTotals ((lead (n := n)).decode ((lead (n := n)).compile.state π tape j)) i = (v i).mass 0 1 := by
  have ⟨rootDone, full⟩ := lead_checked π tape
  have same : (lead (n := n)).compile.state π tape j = (lead (n := n)).compile.state π tape n := by
    rcases le_total j n with earlier | later
    · exact ((lead (n := n)).compile.state_freeze π tape earlier stops).symm
    · exact (lead (n := n)).compile.state_freeze π tape later rootDone
  rw [same]
  exact full

theorem rootProtocol_solves (stages : ∀ k, BankStage k) (C : ℕ)
    (verified : ∀ k, (stages k).Correct (((C*k^3 : ℕ) : ℝ≥0∞))) (owner : Fin n) :
    (rootProtocol stages owner).Solves ((((2*C+1)*n^3 : ℕ) : ℝ≥0∞)) := by
  let M := lead (n := n)
  let N := bankRecMachine stages n n (.inl (BankEntry.emptyAwards n))
  let handoff := fun s : SeededState 0 Unit => bankRecInitial stages n n (entry stages owner (readTotals s))
  let measured : Measurable handoff :=
    (measurable_bankRecInitial stages n n).comp ((measurable_entry stages owner).comp measurable_readTotals)
  let R := M.thenMachine N handoff measured
  change R.compile.Solves _
  have next (h : History) : N.withInitial (handoff (M.decode h)) =
      bankRecMachine stages n n ((task owner (readTotals (M.decode h))).entry stages) :=
    bankRecMachine_changeInitial stages n n _ _
  constructor
  · apply R.compile.legalOnEveryTrace_of_paths
    intro v π tape j
    by_cases entered : ∃ k ≤ j, M.compile.stopped π tape k
    · obtain ⟨k,hk,stop⟩ := entered
      obtain ⟨l,hl,first⟩ := M.compile.some_first_stop π tape stop
      have before := (M.compile.atFirstStop_iff π tape l).mp first
      let h := M.compile.state π tape l
      have firstPart := M.thenMachine_before N handoff measured π tape l before.2
      let future := suffixTape l tape
      let steps := j-l
      have jEq : j = l+steps := by dsimp [steps]; omega
      let act := task owner (readTotals (M.decode h))
      let T := bankRecMachine stages n n (act.entry stages)
      have cert := lead_recorded_at π tape l before.1
      have post := act.recursive_path stages C verified n (rootTask_valid owner _ cert)
        ((rootTask_population owner _).trans (Nat.le_succ n)) (π.withPrefix h) future steps
      have transitioned := M.thenMachine_after N handoff measured π h (M.decode h) before.1 firstPart.2 future steps
      have state : R.compile.state π tape j = R.compile.continueFrom π h future steps := by
        rw [jEq, R.compile.state_add π tape l steps, firstPart.1]
        rfl
      have command := M.thenMachine_after_command N handoff measured π tape l first future steps
      change R.compile.command (R.compile.continueFrom π h future steps) =
        (N.withInitial (handoff (M.decode h))).compile.command
          ((N.withInitial (handoff (M.decode h))).compile.state (π.withPrefix h) future steps) at command
      rw [next h, ← state] at command
      have readout := transitioned.2.2
      change TranscriptMachine.rightState handoff (R.decode (R.compile.continueFrom π h future steps)) =
        (N.withInitial (handoff (M.decode h))).decode
          ((N.withInitial (handoff (M.decode h))).compile.state (π.withPrefix h) future steps) at readout
      rw [next h, ← state] at readout
      constructor
      · intro i x a cut
        exact post.1 i x a (command.symm.trans cut)
      · intro done
        have allot (s : SeededState 0 Unit ⊕ BankRecState stages n n) :
            R.allocation s = N.allocation (TranscriptMachine.rightState handoff s) := by
          cases s <;> rfl
        change Complete (R.allocation (R.decode (R.compile.state π tape j))) ∧
          IsEnvyFree v (R.allocation (R.decode (R.compile.state π tape j)))
        rw [allot, readout]
        change Complete ((bankRecMachine stages n n (.inl (BankEntry.emptyAwards n))).allocation _) ∧
          IsEnvyFree v ((bankRecMachine stages n n (.inl (BankEntry.emptyAwards n))).allocation _)
        rw [bankRecMachine_allocation]
        exact rootTask_output owner _ cert _ (post.2 (command.symm.trans done))
    · have before (k : ℕ) (hk : k ≤ j) : ¬M.compile.stopped π tape k := fun done => entered ⟨k,hk,done⟩
      have command := M.thenMachine_before_command N handoff measured π tape j before
      exact ⟨fun _ _ _ cut => lead_feasible (M.compile.state_legalTrace π tape j) (command.symm.trans cut),
        fun done => (before j le_rfl (command.symm.trans done)).elim⟩
  · intro v π
    have stops : ∀ᵐ tape ∂tapeLaw, ∃ j, M.compile.stopped π tape j :=
      Filter.Eventually.of_forall fun tape => ⟨n,(lead_checked π tape).1⟩
    have tail (j : ℕ) (tape : RandomTape) (ready : M.compile.state π tape j ∈ M.compile.atFirstStop j) :
        let h := M.compile.state π tape j
        let T := N.withInitial (handoff (M.decode h))
        (∀ᵐ fresh ∂tapeLaw, ∃ k, T.compile.stopped (π.withPrefix h) fresh k) ∧
          (∫⁻ fresh, T.compile.totalQueries (π.withPrefix h) fresh ∂tapeLaw) ≤
            ((2*C*n^3 : ℕ) : ℝ≥0∞) := by
      let h := M.compile.state π tape j
      have recorded := lead_recorded_at π tape j ((M.compile.atFirstStop_iff π tape j).mp ready).1
      let act := task owner (readTotals (M.decode h))
      have cap := rootTask_population owner (readTotals (M.decode h))
      have work := act.recursive_budget stages C verified n (rootTask_valid owner _ recorded)
        (cap.trans (Nat.le_succ n)) (π.withPrefix h)
      have cast : (((2*C*act.population^3 : ℕ) : ℝ≥0∞)) ≤ ((2*C*n^3 : ℕ) : ℝ≥0∞) := by
        exact_mod_cast Nat.mul_le_mul_left (2*C) (Nat.pow_le_pow_left cap 3)
      dsimp only
      rw [next h]
      exact ⟨work.1,work.2.trans cast⟩
    refine ⟨M.thenMachine_almostSure N handoff measured π stops (fun j t f => (tail j t f).1), ?_⟩
    refine (M.thenMachine_expected_le N handoff measured π stops (fun j t f => (tail j t f).2)).trans ?_
    have first : (∫⁻ tape, M.compile.totalQueries π tape ∂tapeLaw) ≤ (n : ℝ≥0∞) := by
      calc
        _ ≤ ∫⁻ _ : RandomTape, (n : ℝ≥0∞) ∂tapeLaw := lintegral_mono (lead_charge π)
        _ = _ := by simp
    apply (add_le_add_left first _).trans
    rw [← Nat.cast_add]
    exact_mod_cast (show n+2*C*n^3 ≤ (2*C+1)*n^3 by
      have cube : n ≤ n^3 := by cases n with
        | zero => decide
        | succ n => simpa using Nat.pow_le_pow_right (show 0 < n+1 by omega) (show 1 ≤ 3 by decide)
      nlinarith)

end
end Cake.Cubic.RootLedger
