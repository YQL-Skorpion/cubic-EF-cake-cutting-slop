import Cake.Cubic.CompactFreshWindow
import Cake.Cubic.CompactFreshUniform

/-! The rectangular proposal budget has enough slots for the optional
buffer and all transfers, even when each accepted window uses its last
allowed seed. A live checkpoint after those slots is already balanced. -/

namespace Cake.Cubic

open NearCubic NearCubic.Physical NearCubic.Dialogue
open scoped Classical
noncomputable section

variable {k : ℕ} [NeZero k] {v : Fin k → Valuation}

def compactOutstanding (p : CompactProgress k) : ℕ :=
  p.2.1 + if p.1.1 = none then 1 else 0

def compactAttemptsLeft (cap : ℕ) (p : CompactProgress k) : ℕ :=
  if compactOutstanding p = 0 then 0 else (compactOutstanding p-1)*cap + p.2.2

theorem compactOutstanding_pos (ref : Fin k) (target : Fin k → ℝ) {p : CompactProgress k} {q : CompactArcPlan k}
    (planned : chooseCompactRound ref target p = some q) : 0 < compactOutstanding p := by
  rcases q with _ | ⟨d,r⟩
  · simp [compactOutstanding,chooseCompactRound_buffer planned]
  · obtain ⟨stored,fuel,_,_⟩ := chooseCompactRound_transfer planned
    simpa [compactOutstanding,stored] using fuel

theorem compactOutstanding_commit (ref : Fin k) (target : Fin k → ℝ) {p : CompactProgress k} {q : CompactArcPlan k}
    (planned : chooseCompactRound ref target p = some q) (cap : ℕ) (out : TaggedArcResult k) :
    compactOutstanding (commitCompactRound cap p out q) + 1 = compactOutstanding p := by
  rcases q with _ | ⟨d,r⟩
  · simp [compactOutstanding,chooseCompactRound_buffer planned,commitCompactRound]
  · obtain ⟨stored,fuel,_,_⟩ := chooseCompactRound_transfer planned
    simpa [compactOutstanding,stored,commitCompactRound] using (Nat.sub_add_cancel (show 1 ≤ p.2.1 by omega))

theorem compactAttemptsLeft_commit (ref : Fin k) (target : Fin k → ℝ) {p : CompactProgress k} {q : CompactArcPlan k}
    (planned : chooseCompactRound ref target p = some q) (cap : ℕ) (out : TaggedArcResult k) (remaining : 0 < p.2.2) :
    compactAttemptsLeft cap (commitCompactRound cap p out q) < compactAttemptsLeft cap p := by
  let next := commitCompactRound cap p out q
  have exactStep := compactOutstanding_commit ref target planned cap out
  change compactOutstanding next + 1 = compactOutstanding p at exactStep
  have available := compactOutstanding_pos ref target planned
  have reset : next.2.2 = cap := by rcases q with _ | ⟨_,_⟩ <;> rfl
  change compactAttemptsLeft cap next < compactAttemptsLeft cap p
  by_cases done : compactOutstanding next = 0
  · simp only [compactAttemptsLeft,if_pos done,if_neg available.ne']
    omega
  · have e : compactOutstanding next - 1 + 1 = compactOutstanding p - 1 := by omega
    rw [compactAttemptsLeft, if_neg done, reset, ← Nat.succ_mul, Nat.succ_eq_add_one, e,
      compactAttemptsLeft, if_neg available.ne']
    omega

variable (ref : Fin k) (scale threshold target : Fin k → ℝ) (amount : ℝ) (cap : ℕ)
variable (targets : ∀ i, 0 ≤ target i) (nonnegative : 0 ≤ amount)
variable (render : CompactCheckpoint k → Allocation (Fin k)) (fallback : Allocation (Fin k))

local notation "D" => compactFreshRound ref scale threshold target amount cap
local notation "DB" => borel_compactFreshRound ref scale threshold target amount cap
local notation "Q" => (2*(k+1))
local notation "chain" => freshRoundsOutput DB Q render fallback

theorem compactFresh_fixed (π : ReplyPolicy v) (tape : RandomTape) (n : ℕ) (p : CompactCheckpoint k)
    (fixed : ∀ a ∈ p, chooseCompactRound ref target a = none) : chain π n p tape = p := by
  induction n generalizing π tape with
  | zero =>
    rw [freshRoundsOutput,Nat.zero_mul]
    rfl
  | succ n ih =>
    let one := drawMachine D DB p Q render fallback
    let earlier := one.compile.state π tape (Q+1)
    have first : (one.decode earlier).checkpoint D = p := by
      apply drawMachine_checkpoint_checked DB Q render fallback π tape p (post := fun _ out => out = p)
      intro u
      cases p with
      | none => exact .ret rfl
      | some a =>
        have noPlan : chooseCompactRound ref target a = none := fixed a (Option.mem_def.mpr rfl)
        simp only [compactFreshRound, Option.elim_some, noPlan, Option.elim_none]
        exact .ret rfl
    rw [freshRounds_succ_output]
    change chain (π.withPrefix earlier) n ((one.decode earlier).checkpoint D) (suffixTape (Q+1) tape) = _
    rw [first]
    exact ih _ _

include targets nonnegative in
theorem compactFresh_round_budget (positive : 0 < cap) {p : CompactProgress k} (good : p.Ready v ref amount)
    (tries : 0 < p.2.2 ∧ p.2.2 ≤ cap) {q : CompactArcPlan k} (planned : chooseCompactRound ref target p = some q)
    (seed : UnitPoint) :
    Checked v (fun ans => ∀ next ∈ ans, next.Ready v ref amount ∧ (0 < next.2.2 ∧ next.2.2 ≤ cap) ∧
      compactAttemptsLeft cap next < compactAttemptsLeft cap p) Q (D (some p,seed)) := by
  let C := compactRoundChart ref target amount p q
  obtain ⟨source,lo,hi⟩ := compactRoundChart_ready ref target amount targets nonnegative good planned
  have startLo : 0 ≤ seed.val * total ref (taggedCells C.1) := mul_nonneg seed.property.1 (lo.trans hi)
  have startHi : seed.val * total ref (taggedCells C.1) ≤ total ref (taggedCells C.1) :=
    mul_le_of_le_one_left (lo.trans hi) seed.property.2
  have cut := taggedCircularChartCut_checked v ref _ C.2 C.1 source startLo startHi lo hi
  simp only [compactFreshRound, Option.elim_some, planned, compactProposal]
  simpa only [Nat.add_zero] using cut.bind (n := 0)
    (fun out => .ret (if out.passes scale ref threshold then some (commitCompactRound cap p out q) else missCompactRound p))
    (p' := fun ans => ∀ next ∈ ans, next.Ready v ref amount ∧ (0 < next.2.2 ∧ next.2.2 ≤ cap) ∧
      compactAttemptsLeft cap next < compactAttemptsLeft cap p) (fun out valid => by
      apply Checked.ret
      split
      · intro next present
        obtain rfl := Option.some.inj (Option.mem_def.mp present)
        refine ⟨commitCompactRound_ready ref target amount cap good planned seed out valid,?_,
          compactAttemptsLeft_commit ref target planned cap out tries.1⟩
        rcases q with _ | ⟨_,_⟩ <;> exact ⟨positive,le_rfl⟩
      · unfold missCompactRound
        split
        · simp
        next notLast =>
          intro next present
          obtain rfl := Option.some.inj (Option.mem_def.mp present)
          have equal : compactOutstanding (p.1,p.2.1,p.2.2-1) = compactOutstanding p := rfl
          have tasks := compactOutstanding_pos ref target planned
          refine ⟨good,⟨by dsimp; omega,by dsimp; omega⟩,?_⟩
          simp only [compactAttemptsLeft,equal,if_neg tasks.ne']
          omega)

include targets nonnegative in
theorem compactFresh_budget_settles (positive : 0 < cap) (π : ReplyPolicy v) (tape : RandomTape) (n : ℕ)
    (p : CompactProgress k) (good : p.Ready v ref amount) (tries : 0 < p.2.2 ∧ p.2.2 ≤ cap)
    (fits : compactAttemptsLeft cap p ≤ n) (final : CompactProgress k) (present : chain π n (some p) tape = some final) :
    chooseCompactRound ref target final = none := by
  induction n generalizing p π tape with
  | zero =>
    rw [freshRoundsOutput,Nat.zero_mul] at present
    change some p = some final at present
    obtain rfl := Option.some.inj present
    cases plan : chooseCompactRound ref target p with
    | none => rfl
    | some q =>
      have tasks := compactOutstanding_pos ref target plan
      simp only [compactAttemptsLeft,if_neg tasks.ne'] at fits
      omega
  | succ n ih =>
    cases planned : chooseCompactRound ref target p with
    | none =>
      rw [compactFresh_fixed ref scale threshold target amount cap render fallback π tape (n+1) (some p)
       (fun a inside => Option.some.inj (Option.mem_def.mp inside) ▸ planned)] at present
      obtain rfl := Option.some.inj present
      exact planned
    | some q =>
      let one := drawMachine D DB (some p) Q render fallback
      let earlier := one.compile.state π tape (Q+1)
      let checkpoint := (one.decode earlier).checkpoint D
      have next := drawMachine_checkpoint_checked DB Q render fallback π tape (some p)
        (post := fun _ ans => ∀ next ∈ ans, next.Ready v ref amount ∧ (0 < next.2.2 ∧ next.2.2 ≤ cap) ∧
          compactAttemptsLeft cap next < compactAttemptsLeft cap p)
        (compactFresh_round_budget ref scale threshold target amount cap targets nonnegative positive good tries planned)
      rw [freshRounds_succ_output] at present
      change chain (π.withPrefix earlier) n checkpoint (suffixTape (Q+1) tape) = some final at present
      cases found : checkpoint with
      | none =>
        rw [found, compactFresh_fixed ref scale threshold target amount cap render fallback _ _ n none (by simp)] at present
        contradiction
      | some nextP =>
        obtain ⟨ready,attempts,remaining⟩ := next nextP (Option.mem_def.mpr found)
        rw [found] at present
        exact ih _ _ _ ready attempts (by omega) present

end
end Cake.Cubic
