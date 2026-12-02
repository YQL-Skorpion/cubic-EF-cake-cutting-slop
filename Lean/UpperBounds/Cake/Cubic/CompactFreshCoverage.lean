import Cake.Cubic.CompactFreshWindow
import Cake.Cubic.FreshRoundSuffix

/-! Every rejecting run exhausts one complete proposal window. Indexed
proposal times permit a union bound even though the donor is adaptive. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

variable {k : ℕ} [NeZero k] {v : Fin k → Valuation}
variable (ref : Fin k) (scale threshold target : Fin k → ℝ) (amount : ℝ) (cap : ℕ)

local notation "D" => compactFreshRound ref scale threshold target amount cap
local notation "DB" => borel_compactFreshRound ref scale threshold target amount cap
local notation "Q" => (2*(k+1))

def CompactTraceStep (ref : Fin k) (target : Fin k → ℝ) (cap : ℕ) (before after : CompactCheckpoint k) : Prop :=
  match before with
  | none => after = none
  | some p => if chooseCompactRound ref target p = none then after = some p
      else after = missCompactRound p ∨ ∃ next, after = some next ∧ next.2.2 = cap

omit [NeZero k] in
theorem compactTrace_fullWindow (z : ℕ → CompactCheckpoint k) (N : ℕ) (positive : 0 < cap)
    (step : ∀ j < N, CompactTraceStep ref target cap (z j) (z (j+1)))
    {p : CompactProgress k} (initial : z 0 = some p) (full : p.2.2 = cap) (failed : z N = none) :
    ∃ j p, j+cap ≤ N ∧ z j = some p ∧ p.2.2 = cap ∧ chooseCompactRound ref target p ≠ none ∧ z (j+cap) = none := by
  let stop := Nat.find (show ∃ j, z j = none from ⟨N,failed⟩)
  have stopWitness : z stop = none := Nat.find_spec (show ∃ j, z j = none from ⟨N,failed⟩)
  have within : stop ≤ N := Nat.find_min' (show ∃ j, z j = none from ⟨N,failed⟩) failed
  have notYet : ∀ j < stop, z j ≠ none := fun j h => Nat.find_min _ h
  have stopPos : 0 < stop := by
    by_contra! h
    have eq : stop = 0 := by omega
    rw [eq,initial] at stopWitness
    contradiction
  have idleNever (j : ℕ) (early : j < stop) (s : CompactProgress k) (current : z j = some s) :
      chooseCompactRound ref target s ≠ none := by
    intro done
    obtain ⟨left, eq⟩ := Nat.exists_eq_add_of_le early.le
    have const : ∀ i ≤ left, z (j+i) = some s := by
      intro i fits
      induction i with
      | zero => exact current
      | succ i ih =>
        have before : j+i < N := by omega
        have move := step (j+i) before
        rw [ih (by omega)] at move
        simpa only [Nat.add_assoc,CompactTraceStep,done,if_pos] using move
    have impossible := const left le_rfl
    rw [← eq,stopWitness] at impossible
    contradiction
  have tracker (j : ℕ) (early : j < stop) (s : CompactProgress k) (current : z j = some s) :
      ∃ first old, first ≤ j ∧ z first = some old ∧ old.2.2 = cap ∧ 0 < s.2.2 ∧ (j-first)+s.2.2 = cap := by
    induction j generalizing s with
    | zero =>
      rw [initial] at current
      obtain rfl := Option.some.inj current
      exact ⟨0,p,le_rfl,initial,full,full ▸ positive,by simp [full]⟩
    | succ j ih =>
      have prevNotNone := notYet j (by omega)
      obtain ⟨last, prev⟩ := Option.ne_none_iff_exists'.mp prevNotNone
      have active := idleNever j (by omega) last prev
      have move := step j (by omega)
      rw [prev] at move
      simp only [CompactTraceStep,if_neg active,current] at move
      rcases move with missed | ⟨updated,eq,fuel⟩
      · unfold missCompactRound at missed
        split at missed
        · contradiction
        next skipped =>
          obtain rfl := Option.some.inj missed
          obtain ⟨first,old,earlier,entry,all,_,chain⟩ := ih (by omega) last prev
          exact ⟨first,old,by omega,entry,all,by dsimp; omega,by dsimp; omega⟩
      · obtain rfl := Option.some.inj eq
        exact ⟨j+1,s,le_rfl,current,fuel,by omega,by simp [fuel]⟩
  obtain ⟨last, eq⟩ : ∃ last, stop = last+1 := ⟨stop-1,by omega⟩
  obtain ⟨s,atLast⟩ := Option.ne_none_iff_exists'.mp (notYet last (by omega))
  obtain ⟨j,old,entryBefore,entry,fullEntry,hasMove,charged⟩ := tracker last (by omega) s atLast
  have active := idleNever last (by omega) s atLast
  have move := step last (by omega)
  rw [atLast, ← eq,stopWitness] at move
  simp only [CompactTraceStep, if_neg active] at move
  have noMore : s.2.2 ≤ 1 := by
    rcases move with missed | ⟨_, impossible, _⟩
    · by_contra! h
      simp [missCompactRound,show ¬s.2.2 ≤ 1 by omega] at missed
    · contradiction
  have exactStop : j+cap = stop := by omega
  exact ⟨j,old,by omega,entry,fullEntry,idleNever j (by omega) old entry,exactStop.symm ▸ stopWitness⟩

variable (render : CompactCheckpoint k → Allocation (Fin k)) (fallback : Allocation (Fin k))
variable (targets : ∀ i, 0 ≤ target i) (nonnegative : 0 ≤ amount)

local notation "M" => freshRounds DB Q render fallback
local notation "chain" => freshRoundsOutput DB Q render fallback

include targets nonnegative in
theorem compactTrace_step_run (π : ReplyPolicy v) (tape : RandomTape) (N j : ℕ) (within : j < N)
    (start : CompactCheckpoint k) (ready : start.Ready v ref amount) :
    let get := fun i : ℕ => FreshRoundState.checkpoint D N ((M N start).decode ((M N start).compile.state π tape (i*(Q+1))))
    CompactTraceStep ref target cap (get j) (get (j+1)) := by
  let original := M N start
  let h := original.compile.state π tape (j*(Q+1))
  let future := suffixTape (j*(Q+1)) tape
  let now := FreshRoundState.checkpoint D N (original.decode h)
  have safe : now.Ready v ref amount := by
    change (FreshRoundState.checkpoint D N (original.decode h)).Ready v ref amount
    have obs := freshRounds_prefix_checkpoint DB Q render fallback π tape N j start within.le
    dsimp only at obs
    rw [obs]
    exact freshRoundsOutput_invariant DB Q render fallback π tape j start (CompactCheckpoint.Ready v ref amount) ready
      (fun _ good seed => (compactFreshRound_certified ref scale threshold target amount targets nonnegative cap good seed).1)
  have align : N-j+j = N := Nat.sub_add_cancel within.le
  have extra : 1 ≤ N-j := by omega
  have shifted := freshRounds_continue_output DB Q render fallback π tape future j (N-j) 1 start extra
  have predicted : FreshRoundState.checkpoint D N (original.decode (original.compile.state π tape ((j+1)*(Q+1)))) =
      chain (π.withPrefix h) 1 now future := by
    dsimp only at shifted
    rw [align] at shifted
    change FreshRoundState.checkpoint D N
      (original.decode (original.compile.continueFrom π h future (1*(Q+1)))) = _ at shifted
    have joined : original.compile.state π tape (j*(Q+1)+(Q+1)) =
        original.compile.continueFrom π h future (Q+1) := original.compile.state_add π tape (j*(Q+1)) (Q+1)
    rw [Nat.one_mul, ← joined] at shifted
    rw [Nat.succ_mul]
    exact shifted
  dsimp only
  rw [predicted]
  change CompactTraceStep ref target cap now _
  let one := drawMachine D DB now Q render fallback
  let previous := one.compile.state (π.withPrefix h) future (Q+1)
  have oneBlock : chain (π.withPrefix h) 1 now future = (one.decode previous).checkpoint D := by
    rw [show (1 : ℕ) = 0+1 by rfl, freshRounds_succ_output, freshRoundsOutput,Nat.zero_mul]
    rfl
  rw [oneBlock]
  rcases present : now with _ | s
  · exact drawMachine_checkpoint_checked DB Q render fallback (π.withPrefix h) future now
      (post := fun _ out => out = none) (fun _ => by rw [present]; exact .ret rfl)
  · have known := safe s (Option.mem_def.mpr present)
    by_cases idle : chooseCompactRound ref target s = none
    · simp only [CompactTraceStep, if_pos idle]
      exact drawMachine_checkpoint_checked DB Q render fallback (π.withPrefix h) future now
        (post := fun _ out => out = some s) (fun _ => by rw [present]; simp [compactFreshRound,idle]; exact .ret rfl)
    · simp only [CompactTraceStep, if_neg idle]
      exact drawMachine_checkpoint_checked DB Q render fallback (π.withPrefix h) future now
        (post := fun _ out => out = missCompactRound s ∨ ∃ next, out = some next ∧ next.2.2 = cap)
        (fun seed => by rw [present]; exact compactFresh_active_effect ref scale threshold target amount cap targets nonnegative s known idle seed)

end
end Cake.Cubic
