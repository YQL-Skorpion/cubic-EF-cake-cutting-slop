import Cake.NearCubic.Attempt
import Cake.NearCubic.BranchCost

/-! The outer phase controller of Appendix A. A builder supplies the
proposal for a given list of frozen, measured tests. The controller restarts
on the original bank and charges failed attempts to the class count of the
actual returned partition. -/
namespace Cake.NearCubic.Rounding
open Physical
noncomputable section
variable {n c : ℕ} [NeZero n]

structure Division (n c : ℕ) where
  frozen : Signature n
  tests : List (PhysicalTest n)
  phaseNo : ℕ
  proposed : State n c
  pieces : Fin c → List (Cell n)

abbrev Builder (n c : ℕ) := ℕ → Signature n → List (PhysicalTest n) → Dialogue (Fin n) (State n c)

def divisions (build : Builder n c) (owner : Fin c) (b : ℕ) :
    ℕ → ℕ → Signature n → List (PhysicalTest n) → Dialogue (Fin n) (Option (Division n c))
  | 0,_,_,_ => .ret none
  | fuel+1,l,sig,logs => (build l sig logs).bind fun s =>
    (attempt s sig (classes sig).card b l owner).bind (fun
      | .done pieces => .ret (some ⟨sig,logs,l,s,pieces⟩)
      | .restart e newTests => divisions build owner b fuel (l+1) e (logs++newTests))

omit [NeZero n] in
theorem TestHistory.weaken {v : Fin n → Valuation} {g g' : ℝ} {s e logs}
    (h : TestHistory v g s e logs) (smaller : g' ≤ g) : TestHistory v g' s e logs := by
  induction h with
  | empty => exact .empty _
  | add t ledger gap grows _ ih => exact .add t ledger (fun i => smaller.trans (gap i)) grows ih

omit [NeZero n] in
theorem TestHistory.count {v : Fin n → Valuation} {g : ℝ} {s e logs}
    (h : TestHistory v g s e logs) : logs.length+(classes s).card ≤ (classes e).card := by
  induction h with
  | empty => simp
  | add _ _ _ grows _ ih => simp only [List.length_cons]; omega

def Prepared (v : Fin n → Valuation) (s : State n c) (t M : ℕ) : Prop :=
  s.sound v ∧ s.count≤M ∧ 2*(2*t*c+1)≤M ∧ s.cap n

def phasePrice (n c b setup : ℕ) := setup + 200*(b+1)^2*(2*c+1)*n

private theorem phase_cost {n c b t setup : ℕ} (ht : 1≤t) :
    setup+100*(b+1)^2*((2*t*c+1)*(2*n)) ≤ phasePrice n c b setup*t := by
  have s := Nat.mul_le_mul_left setup ht
  have e := Nat.mul_le_mul_left (200*(b+1)^2*n) ht
  unfold phasePrice; nlinarith

/-- A checked builder need only produce a feasible numerical chart proposal
on the accumulated boundaries. Its output may depend on the transcript. -/
theorem divisions_complete_with (v : Fin n → Valuation) (build : Builder n c) (owner : Fin c)
    (b M setup : ℕ) (initial : Signature n) (bpos : 1≤b) (cells : M≤2^b) (buyers : n≤2^b)
    (usable : ℕ → Signature n → List (PhysicalTest n) → Prop)
    (advance : ∀ l sig logs state e adds q₀ q₁, l≤b →
      TestHistory v (gapSize b l) initial sig logs → usable l sig logs →
      Dialogue.Completes v (build l sig logs) state q₀ →
      Dialogue.Completes v (attempt state sig (classes sig).card b l owner) (.restart e adds) q₁ →
      usable (l+1) e (logs++adds))
    (make : ∀ l sig logs, usable l sig logs → l≤b → TestHistory v (gapSize b l) initial sig logs →
      Dialogue.Checked v (fun s => Prepared v s (classes sig).card M) setup (build l sig logs))
    (fuel l : ℕ) (sig : Signature n) (logs : List (PhysicalTest n))
    (depth : l+fuel=b+1) (growth : 2^l ≤ (classes sig).card)
    (available : usable l sig logs) (past : TestHistory v (gapSize b l) initial sig logs)
    {out q} (done : Dialogue.Completes v (divisions build owner b fuel l sig logs) out q) :
    ∃ z, out=some z ∧ usable z.phaseNo z.frozen z.tests ∧ TestHistory v (gapSize b z.phaseNo) initial z.frozen z.tests ∧
      (∃ a, Dialogue.Completes v (build z.phaseNo z.frozen z.tests) z.proposed a) ∧
      (∃ a, Dialogue.Completes v (attempt z.proposed z.frozen (classes z.frozen).card b z.phaseNo owner) (.done z.pieces) a) ∧
      (∀ j, Sound v (z.pieces j)) ∧
      (∀ i j, |total i (z.pieces j) - z.proposed.value i j| ≤ accuracy b z.phaseNo) ∧
      q+phasePrice n c b setup*(classes sig).card ≤ 2*phasePrice n c b setup*(classes z.frozen).card := by
  induction fuel generalizing l sig logs out q with
  | zero =>
    have lt : b < l := by omega
    have p := (Nat.pow_lt_pow_right (by decide : 1<2) lt)
    have cap := (classes_le sig).trans buyers
    omega
  | succ fuel ih =>
    have lb : l≤b := by omega
    have bought := make l sig logs available lb past
    simp only [divisions] at done
    obtain ⟨s,q₀,q₁,first,rest,rfl⟩ := Dialogue.Completes.bind_iff _ |>.mp done
    obtain ⟨⟨ledger,small,limit,cap⟩,cost₀⟩ := first.checked bought
    obtain ⟨answer,qₐ,q₂,test,remaining,rfl⟩ := Dialogue.Completes.bind_iff _ |>.mp rest
    obtain ⟨status,costₐ⟩ := test.checked (attempt_checked v s _ _ _ _ _ owner bpos lb cells buyers ledger small limit cap)
    have positive : 1 ≤ (classes sig).card := (Nat.one_le_pow _ _ (by decide)).trans growth
    have charge := (Nat.add_le_add cost₀ costₐ).trans (phase_cost (b := b) positive)
    cases answer with
    | done pieces =>
      cases remaining
      refine ⟨_,rfl,available,past,⟨q₀,first⟩,⟨qₐ,test⟩,status.1,status.2,?_⟩
      dsimp only; nlinarith
    | restart e addition =>
      have nextDepth : l+1+fuel=b+1 := by omega
      have grown : 2^(l+1) ≤ (classes e).card := by
        rw [pow_succ,Nat.mul_comm]; exact (Nat.mul_le_mul_left _ growth).trans status.2
      have history := (past.weaken (gap_decreases b l)).append status.1
      obtain ⟨z,rfl,avail,hist,built,executed,sound,acc,bill⟩ := ih _ _ _ nextDepth grown
        (advance _ _ _ _ _ _ _ _ lb past available first test) history remaining
      refine ⟨z,rfl,avail,hist,built,executed,sound,acc,?_⟩
      have jump := Nat.mul_le_mul_left (phasePrice n c b setup) status.2
      nlinarith

end
end Cake.NearCubic.Rounding
