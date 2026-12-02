import Cake.NearCubic.RoundState
import Cake.NearCubic.Representatives
import Cake.NearCubic.PhaseBounds

/-! One complete rounding phase. Tests are compiled from the current recorded
cell values. A failed phase returns all retained physical tests, and the next
phase can start afresh on the original bank. -/
namespace Cake.NearCubic.Rounding
open Physical Finset
noncomputable section
open Classical
variable {n c : ℕ} [NeZero n]

structure PhysicalTest (n : ℕ) where
  chart : List (Cell n)
  center : ℝ

def PhysicalTest.extend (test : PhysicalTest n) (s : Signature n) : Signature n :=
  fun i => decide (test.center < total i test.chart) :: s i

inductive TestHistory (v : Fin n → Valuation) (g : ℝ) :
    Signature n → Signature n → List (PhysicalTest n) → Prop where
  | empty (s) : TestHistory v g s s []
  | add {s e logs} (t : PhysicalTest n) (ledger : Sound v t.chart)
      (gap : ∀ i, g ≤ |total i t.chart - t.center|)
      (increase : (classes s).card < (classes (t.extend s)).card)
      (tail : TestHistory v g (t.extend s) e logs) : TestHistory v g s e (t::logs)

def table (s : State n c) (i : Fin n) (a : Fin s.count) := total i (s.chart a)

private def stamp (s : State n c) {g : ℝ} (t : GapTest (table s) g) : PhysicalTest n :=
  ⟨s.chart t.cell,t.center⟩

omit [NeZero n] in
theorem stamp_history (v : Fin n → Valuation) (s : State n c) (ledger : s.sound v)
    {g start stop log} (h : Tested (table s) g start stop log) :
    TestHistory v g start stop (log.map (stamp s)) := by
  induction h with
  | nil => exact .empty _
  | cons t grows _ ih => exact .add _ (ledger.2 _) t.separates grows ih

omit [NeZero n] in
theorem TestHistory.append {v : Fin n → Valuation} {g s t u l m}
    (x : TestHistory v g s t l) (y : TestHistory v g t u m) :
    TestHistory v g s u (l++m) := by
  induction x with
  | empty => exact y
  | add p ledger gap inc _ ih => exact .add p ledger gap inc (ih y)

structure Refined (s : State n c) (sig : Signature n) (t : ℕ) (g ξ : ℝ) where
  finalSig : Signature n
  tests : List (GapTest (table s) g)
  checked : Tested (table s) g sig finalSig tests
  status : 2*t ≤ (classes finalSig).card ∨ (classes finalSig).card < 2*t ∧ Close finalSig (table s) ξ

def prepareRound (s : State n c) (sig : Signature n) (t : ℕ) (g ξ : ℝ)
    (pos : 0<g) (scale : (2*(n:ℝ)+2)*g ≤ ξ) : Refined s sig t g ξ :=
  Classical.choice (by obtain ⟨e,l,h,a⟩ := refine_or_double (table s) sig t pos scale; exact ⟨⟨e,l,h,a⟩⟩)

inductive Result (n c : ℕ) where
  | restart (sig : Signature n) (tests : List (PhysicalTest n))
  | done (s : State n c) (sig : Signature n) (tests : List (PhysicalTest n))

def Result.prepend (l : List (PhysicalTest n)) : Result n c → Result n c
  | .restart s t => .restart s (l++t)
  | .done z s t => .done z s (l++t)

/-- The strategy only sees the ledger, frozen class count, and target
accuracies. Its recursive calls are ordinary deterministic dialogues. -/
def phase (t : ℕ) (g ξ : ℝ) (pos : 0<g) (scale : (2*(n:ℝ)+2)*g ≤ ξ) :
    ℕ → State n c → Signature n → Dialogue (Fin n) (Result n c)
  | 0,s,sig => .ret (.done s sig [])
  | fuel+1,s,sig =>
    if zero : s.count=0 then .ret (.done s sig [])
    else
      haveI : NeZero s.count := ⟨zero⟩
      let a := prepareRound s sig t g ξ pos scale
      let log := a.tests.map (stamp s)
      if 2*t ≤ (classes a.finalSig).card then .ret (.restart a.finalSig log)
      else
        let rep := representative a.finalSig
        let u := getPivot s.plan (fun i j => total (rep i) (s.chart j))
        (physicalRound s.chart s.plan rep u).bind fun lr =>
          (phase t g ξ pos scale fuel (nextState s rep u lr) a.finalSig).bind
            (fun result => .ret (result.prepend log))

/-- The end state records the true masses of the final physical charts. -/
def PhaseResult (v : Fin n → Valuation) (start : State n c) (sig : Signature n)
    (t fuel M : ℕ) (g ξ cap : ℝ) : Result n c → Prop
  | .restart e logs => TestHistory v g sig e logs ∧ 2*t ≤ (classes e).card
  | .done out e logs => TestHistory v g sig e logs ∧ out.sound v ∧ out.count ≤ M ∧
      out.cap ((3/4)^fuel*cap) ∧
      ∀ i j, |out.value i j - start.value i j| ≤ fuel * (M:ℝ) * ξ

theorem phase_checked (v : Fin n → Valuation) (t : ℕ) (g ξ : ℝ) (pos : 0<g)
    (scale : (2*(n:ℝ)+2)*g ≤ ξ) (fuel M : ℕ) (s : State n c) (sig : Signature n)
    {cap : ℝ} (ledger : s.sound v) (size : s.count ≤ M) (limit : 2*(2*t*c+1) ≤ M) (small : s.cap cap) :
    Dialogue.Checked v (PhaseResult v s sig t fuel M g ξ cap) (fuel*((2*t*c+1)*(2*n)))
      (phase t g ξ pos scale fuel s sig) := by
  have ξ0 : 0 ≤ ξ := le_trans (by positivity) scale
  induction fuel generalizing s sig cap with
  | zero =>
    exact .ret ⟨.empty _,ledger,size,by simpa using small,by simp⟩
  | succ fuel ih =>
    simp only [phase]
    split
    next zero =>
      apply Dialogue.Checked.ret
      refine ⟨.empty _,ledger,size,?_,?_⟩
      · intro a; exact False.elim (by have := a.isLt; omega)
      · intro i j; simp only [sub_self,abs_zero]; positivity
    next nz =>
      haveI : NeZero s.count := ⟨nz⟩
      let a := prepareRound s sig t g ξ pos scale
      have history := stamp_history v s ledger a.checked
      split
      next doubled => exact .ret ⟨history,doubled⟩
      next cont =>
        have few := a.status.resolve_left cont
        let rep := representative a.finalSig
        let u := getPivot s.plan (fun i j => total (rep i) (s.chart j))
        have half := physicalRound_checked v s.chart ledger.2 s.plan rep u
        have countBound : (classes a.finalSig).card*c+1 ≤ 2*t*c+1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right c few.1.le) _
        have paid := half.larger (Nat.mul_le_mul_right (2*n) countBound)
        rw [show (fuel+1)*((2*t*c+1)*(2*n)) = ((2*t*c+1)*(2*n))+fuel*((2*t*c+1)*(2*n)) by ring]
        apply paid.bind
        intro lr physical
        let next := nextState s rep u lr
        have countNext : next.count ≤ M := by
          change u.free.card + u.free.card ≤ M
          have bound := u.few.trans countBound; omega
        have recursive := ih next a.finalSig (nextState_sound s rep v ledger u physical) countNext
          (nextState_cap s rep v small u physical)
        apply recursive.bind (n := 0)
        intro out result
        apply Dialogue.Checked.ret
        cases out with
        | restart finalSig tests =>
          exact ⟨history.append result.1,result.2⟩
        | done out finalSig tests =>
          obtain ⟨past,valid,count,cap',err⟩ := result
          refine ⟨history.append past,valid,count,?_,?_⟩
          · convert cap' using 1; rw [pow_succ]; ring
          · intro i j
            have pivot := pivot_error s.chart s.plan rep u i j (classOf a.finalSig i) (few.2.to_rep i)
            have nextErr : |next.value i j-s.value i j| ≤ M*ξ := by
              rw [show next.value i j = _ from nextState_value s rep v u physical i j,State.value,add_sub_add_left_eq_sub]
              exact pivot.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast size) ξ0)
            have tri := abs_add_le (out.value i j-next.value i j) (next.value i j-s.value i j)
            rw [sub_add_sub_cancel] at tri
            push_cast; nlinarith [err i j]

end
end Cake.NearCubic.Rounding
