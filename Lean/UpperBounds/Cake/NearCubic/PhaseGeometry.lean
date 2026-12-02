import Cake.NearCubic.RoundPhase
import Cake.NearCubic.ChartGeometry

/-! Conservation and chart order along the actual phase query dialogue. -/
namespace Cake.NearCubic.Rounding
noncomputable section
open Classical Physical Finset
variable {n c : ℕ} [NeZero n]

def PhaseGeometry (s : State n c) : Result n c → Prop
  | .restart _ log => ∀ test ∈ log, chartSlice s test.chart
  | .done out _ log => (∀ x, out.sheet (atPoint x) = s.sheet (atPoint x)) ∧
    ∀ test ∈ log, chartSlice s test.chart

theorem phase_geometry (v : Fin n → Valuation) (t : ℕ) (g ξ : ℝ) (pos : 0 < g)
    (scale : (2*(n:ℝ)+2)*g ≤ ξ) (fuel : ℕ) (s : State n c) (sig : Signature n)
    (ledger : s.sound v) :
    Dialogue.Checked v (PhaseGeometry s) (fuel*((2*t*c+1)*(2*n)))
      (phase t g ξ pos scale fuel s sig) := by
  induction fuel generalizing s sig with
  | zero => exact .ret ⟨fun _ => rfl,by simp⟩
  | succ fuel ih =>
    simp only [phase]
    split
    next zero => exact .ret ⟨fun _ => rfl,by simp⟩
    next nz =>
      haveI : NeZero s.count := ⟨nz⟩
      let a := prepareRound s sig t g ξ pos scale
      let stampHere := fun (z : GapTest (table s) g) => (⟨s.chart z.cell,z.center⟩ : PhysicalTest n)
      have own : ∀ test ∈ a.tests.map stampHere, chartSlice s test.chart := by
        intro test mem
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp mem
        exact ⟨z.cell,.whole _⟩
      split
      next doubles => exact .ret own
      next cont =>
        have few := a.status.resolve_left cont
        let rep := representative a.finalSig
        let u := getPivot s.plan (fun i j => total (rep i) (s.chart j))
        have half := physicalRound_checked v s.chart ledger.2 s.plan rep u
        have countBound := Nat.add_le_add_right (Nat.mul_le_mul_right c few.1.le) 1
        have paid := half.larger (Nat.mul_le_mul_right (2*n) countBound)
        rw [show (fuel+1)*((2*t*c+1)*(2*n)) = ((2*t*c+1)*(2*n))+fuel*((2*t*c+1)*(2*n)) by ring]
        apply paid.bind
        intro lr physical
        let next := nextState s rep u lr
        have recursive := ih next a.finalSig (nextState_sound s rep v ledger u physical)
        apply recursive.bind (n := 0)
        intro out future
        apply Dialogue.Checked.ret
        have extend {logs : List (PhysicalTest n)} (hist : ∀ test ∈ logs, chartSlice next test.chart) :
            ∀ test ∈ a.tests.map stampHere ++ logs, chartSlice s test.chart := by
          intro z hz
          exact (List.mem_append.mp hz).elim (own z) (fun h => nextState_slice s rep u physical (hist z h))
        cases out with
        | restart e logs => exact extend future
        | done finalState e logs =>
          refine ⟨fun x => (future.1 x).trans (nextState_sheet s rep u physical (atPoint x)),extend future.2⟩

end
end Cake.NearCubic.Rounding
