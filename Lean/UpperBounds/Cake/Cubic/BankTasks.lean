import Cake.Cubic.BankStageExecution

/-! A recursive entry remembers the physical bank at its own row
dimension. The execution itself receives only the stage's public entry
state. The retained ticket is used in the correctness induction. -/

namespace Cake.Cubic

open Cake.NearCubic Cake.NearCubic.Physical MeasureTheory Set Finset
open scoped Classical ENNReal
noncomputable section

namespace AgentChart

variable {n k l : ℕ}

theorem eraseRows_append (a b : List (Cell k)) :
    eraseRows n (a ++ b) = eraseRows n a ++ eraseRows n b := by
  exact List.map_append ..

theorem eraseRows_eraseRows (a : List (Cell l)) : eraseRows n (eraseRows k a) = eraseRows n a := by
  unfold eraseRows
  rw [List.map_map]
  rfl

theorem liftAward_append (name : Roster k n) (a b : BankAwards k) (i : Fin n) :
    liftAward name (fun j => a j ++ b j) i = liftAward name a i ++ liftAward name b i := by
  by_cases inside : i ∈ Set.range name
  · obtain ⟨j,rfl⟩ := inside
    simp only [liftAward_inside, eraseRows_append]
  · simp only [liftAward_outside name _ i inside, List.nil_append]

theorem liftAward_trans (name : Roster k n) (child : Roster l k) (award : BankAwards l) (i : Fin n) :
    liftAward (child.trans name) award i = liftAward name (liftAward child award) i := by
  by_cases outer : i ∈ Set.range name
  · obtain ⟨j,rfl⟩ := outer
    rw [liftAward_inside]
    by_cases inner : j ∈ Set.range child
    · obtain ⟨d,rfl⟩ := inner
      have hit : (child.trans name) d = name (child d) := rfl
      rw [← hit, liftAward_inside, liftAward_inside, eraseRows_eraseRows]
    · have absent : name j ∉ Set.range (child.trans name) := by
        rintro ⟨d,eq⟩
        exact inner ⟨d,name.injective eq⟩
      rw [liftAward_outside _ _ _ absent, liftAward_outside _ _ _ inner]
      rfl
  · have absent : i ∉ Set.range (child.trans name) := by
      rintro ⟨d,rfl⟩
      exact outer ⟨child d,rfl⟩
    rw [liftAward_outside _ _ _ absent, liftAward_outside _ _ _ outer]

end AgentChart

inductive BankTask (n : ℕ) where
  | archive (awards : BankAwards n)
  | work {k : ℕ} (names : Roster k n) (chart : List (Cell k))

namespace BankTask

variable {n : ℕ}

def population : BankTask n → ℕ
  | .archive _ => 0
  | @work _ k _ _ => k

def entry (stages : ∀ k, BankStage k) : BankTask n → BankEntry stages n
  | .archive a => .inl a
  | .work names chart => BankEntry.enter names chart

def Valid (v : Fin n → Valuation) : BankTask n → Prop
  | .archive _ => True
  | .work name chart => PositiveBank (v ∘ name) chart

def Output (v : Fin n → Valuation) : BankTask n → BankAwards n → Prop
  | .archive a, out => out = a
  | .work name chart, out =>
    ∃ certificate : FairBankAllocation (v ∘ name) chart, out = AgentChart.liftAward name certificate.awards

variable {stages : ∀ k, BankStage k} {v : Fin n → Valuation}
    (q : ℕ → ℝ≥0∞) (checked : ∀ k, (stages k).Correct (q k))
    (task : BankTask n) (valid : task.Valid v) (π : ReplyPolicy v)

local notation "First" => BankEntry.machine (task.entry stages)

include checked valid

theorem first_budget :
    (∀ᵐ tape ∂tapeLaw, ∃ j, (First).compile.stopped π tape j) ∧
    (∫⁻ tape, (First).compile.totalQueries π tape ∂tapeLaw) ≤ q task.population := by
  rcases task with a | ⟨name, bank⟩
  · refine ⟨Filter.Eventually.of_forall (fun _ => ⟨0,rfl⟩), ?_⟩
    have empty : ∀ tape, (BankEntry.machine (.inl a : BankEntry stages n)).compile.totalQueries π tape = 0 :=
      fun tape => by
        have done : (BankEntry.machine (.inl a : BankEntry stages n)).compile.stopped π tape 0 := rfl
        unfold RandomProtocol.totalQueries
        have tags (j : ℕ) : (BankEntry.machine (.inl a : BankEntry stages n)).compile.command
            ((BankEntry.machine (.inl a : BankEntry stages n)).compile.state π tape j) = Instruction.finish := by
          rw [RandomProtocol.state_freeze _ π tape (Nat.zero_le j) done]
          exact done
        simp only [tags, Instruction.finish, Instruction.queryCharge, tsum_zero]
    simp [entry, empty]
  · exact BankEntry.frame_budget name bank π (checked _) valid

theorem first_feasible (tape : RandomTape) (j : ℕ) (i : Fin n) (x : UnitPoint)
    (a : IntervalRW.RequestedValue)
    (request : (First).compile.command ((First).compile.state π tape j) = Instruction.ask (.inr (i,x,a))) :
    a.val ≤ (v i).mass x.val 1 := by
  rcases task with archived | ⟨name, bank⟩
  · have stopped : (BankEntry.machine (.inl archived : BankEntry stages n)).compile.stopped π tape 0 := rfl
    change (BankEntry.machine (.inl archived : BankEntry stages n)).compile.command
      ((BankEntry.machine (.inl archived : BankEntry stages n)).compile.state π tape j) = _ at request
    rw [RandomProtocol.state_freeze _ π tape (Nat.zero_le j) stopped] at request
    change Instruction.finish = Instruction.ask _ at request
    simp [Instruction.finish, Instruction.ask] at request
  · exact BankEntry.frame_feasible name bank π tape (checked _) valid j i x a request

omit checked valid in
private theorem splitTask_valid {k : ℕ} (name : Roster k n) (bank : List (Cell k))
    (good : PositiveBank (v ∘ name) bank) (A : BilateralSplit (v ∘ name) bank) :
    (BankTask.work ((smallerNames A.side).trans name)
      (AgentChart.restrict (smallerNames A.side) A.allocation.residue)).Valid v := by
  refine ⟨Finset.card_pos.mpr A.smaller_nonempty, AgentChart.restrict_sound _ A.allocation.residue_sound, ?_, ?_⟩
  · intro i
    rw [AgentChart.restrict_total]
    exact A.allocation.residue_positive _
  · intro x
    rw [AgentChart.restrict_content]
    have conservation := A.allocation.conserve x
    have sparsity := good.sparse x
    omega

theorem first_drives_child (tape : RandomTape) (j : ℕ) (stop : (First).compile.stopped π tape j) :
    let s := (First).decode ((First).compile.state π tape j)
    let step := BankEntry.descend s
    ∃ child : BankTask n, child.Valid v ∧ 2*child.population ≤ task.population ∧
      step.2 = child.entry stages ∧
      ∀ out, child.Output v out → task.Output v (fun i => step.1 i ++ out i) := by
  cases task with
  | archive archived =>
    have stopped : (BankEntry.machine (.inl archived : BankEntry stages n)).compile.stopped π tape 0 := rfl
    have frozen := (BankEntry.machine (.inl archived : BankEntry stages n)).compile.state_freeze
      π tape (Nat.zero_le j) stopped
    change ∃ child : BankTask n, child.Valid v ∧ 2*child.population ≤ 0 ∧
      (BankEntry.descend ((BankEntry.machine (.inl archived : BankEntry stages n)).decode
        ((BankEntry.machine (.inl archived : BankEntry stages n)).compile.state π tape j))).2 =
        child.entry stages ∧ _
    rw [frozen]
    refine ⟨.archive archived, trivial, by simp [population], rfl, ?_⟩
    intro out eq
    change out = archived at eq
    rw [eq]
    dsimp only [entry]
    rw [frozen]
    rfl
  | @work k name bank =>
    have certified := BankEntry.frame_certified name bank π tape (checked k) valid j stop
    let localStage := (stages k).run bank
    let localState := localStage.decode (localStage.compile.state
      (π.restrict (measurable_rosterApply name)) tape j)
    let M := BankEntry.machine (BankEntry.enter (stages := stages) name bank)
    have reached : M.decode (M.compile.state π tape j) =
        .inr ⟨k,name,localState⟩ := certified.1
    have contract : BankStageCertified (v := v ∘ name) (bank := bank) ((stages k).result localState) :=
      certified.2
    generalize res_eq : (stages k).result localState = res at contract
    dsimp only [entry]
    change ∃ child : BankTask n, child.Valid v ∧ 2*child.population ≤ k ∧
      (BankEntry.descend (M.decode (M.compile.state π tape j))).2 = child.entry stages ∧ _
    rw [reached]
    unfold BankEntry.descend
    simp only [res_eq]
    cases contract with
    | complete A =>
      refine ⟨.archive (AgentChart.liftAward name A.awards), trivial, by simp [population], rfl, ?_⟩
      intro out saved
      exact ⟨A, saved⟩
    | split A fit =>
      let savedSplit := A.toProtected fit
      refine ⟨.work (savedSplit.childNames.trans name) savedSplit.childBank,
        splitTask_valid name bank valid A, savedSplit.population_half, rfl, ?_⟩
      intro out accepted
      obtain ⟨fair,eq⟩ := accepted
      refine ⟨savedSplit.appendChild valid.sparse fair, ?_⟩
      rw [eq]
      funext i
      change AgentChart.liftAward name A.allocation.awards i ++
        AgentChart.liftAward (savedSplit.childNames.trans name) fair.awards i =
        AgentChart.liftAward name
          (fun j => A.allocation.awards j ++ AgentChart.liftAward savedSplit.childNames fair.awards j) i
      rw [AgentChart.liftAward_trans, AgentChart.liftAward_append]

theorem first_small_output (small : task.population ≤ 1) (tape : RandomTape) (j : ℕ)
    (stop : (First).compile.stopped π tape j) :
    task.Output v (BankEntry.awards ((First).decode ((First).compile.state π tape j))) := by
  cases task with
  | archive archived =>
    have stopped : (BankEntry.machine (.inl archived : BankEntry stages n)).compile.stopped π tape 0 := rfl
    change BankEntry.awards ((BankEntry.machine (.inl archived : BankEntry stages n)).decode
      ((BankEntry.machine (.inl archived : BankEntry stages n)).compile.state π tape j)) = archived
    rw [RandomProtocol.state_freeze _ π tape (Nat.zero_le j) stopped]
    rfl
  | @work k name bank =>
    have cert := BankEntry.frame_certified name bank π tape (checked k) valid j stop
    dsimp only at cert
    dsimp only [entry]
    rw [cert.1]
    let L := (stages k).run bank
    let s := L.decode (L.compile.state (π.restrict (measurable_rosterApply name)) tape j)
    have contract : BankStageCertified (v := v ∘ name) (bank := bank) ((stages k).result s) := cert.2
    generalize eq : (stages k).result s = res at contract
    cases contract with
    | complete A =>
      refine ⟨A,?_⟩
      change AgentChart.liftAward name ((stages k).result s).1 = _
      rw [eq]
    | split A fit =>
      have child := (A.toProtected fit).population_half
      have nonempty := Finset.card_pos.mpr A.smaller_nonempty
      change k ≤ 1 at small
      change 2 * (smallerSide A.side).card ≤ k at child
      exact (by omega : False).elim

end BankTask
end
end Cake.Cubic
