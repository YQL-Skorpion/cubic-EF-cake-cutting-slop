import Cake.SingleLog.PhysicalChild
import Cake.SingleLog.MarketSteps

/-! Store the physical split's seed in the recursive market. The child seed
uses the buyers' current order; market rates are attached to the corresponding
physical labels, even when the incumbent is not the identity. -/
namespace Cake.SingleLog.PhysicalSplit
open Cake.NearCubic Cake.NearCubic.Physical Cake.NearCubic.Stage
open Cake.SingleLog.Markets Finset Classical
noncomputable section
variable {n : ℕ} {s : Market n} {side : Fin s.k → Bool} {β : ℝ}

/-- The child rates in the actual label order of the recursive market. -/
def ChildPlan.instruction (seed : ChildPlan (fun i j => s.graph i (s.incumbent j))
    (fun i j => s.fixedAmount i (s.incumbent j)) side (Stage.tolerance s.k) β) : Instruction s.k where
  side := side
  rate j := seed.rate (s.incumbent.symm j)
  margin := β

theorem ChildPlan.instructed_ready (seed : ChildPlan (fun i j => s.graph i (s.incumbent j))
    (fun i j => s.fixedAmount i (s.incumbent j)) side (Stage.tolerance s.k) β)
    (b : ℕ) (v : Fin n → Valuation) (eligible : Eligible v s)
    (positive : ∀ i, 0 < total i s.bank) (β0 : 0 < β) (β1 : β ≤ 3/4)
    (fine : Schedule.lambda b s.k^30 ≤ β) :
    (⟨s,some seed.instruction⟩ : Node n).ready b v := by
  refine ⟨eligible,?_⟩
  intro p got
  obtain rfl := Option.some.inj got
  refine ⟨positive,β0,β1,fine,fun j => seed.nonneg _,?_,seed.separates,?_,?_⟩
  · exact (s.incumbent.symm.sum_comp seed.rate).trans_le seed.spent
  · simpa only [instruction,Equiv.symm_apply_apply] using seed.internal
  · simpa only [instruction,Equiv.symm_apply_apply] using seed.apart

/-- The debt is the loss of cubes for these exact sides. -/
theorem ChildPlan.instructed_debt (seed : ChildPlan (fun i j => s.graph i (s.incumbent j))
    (fun i j => s.fixedAmount i (s.incumbent j)) side (Stage.tolerance s.k) β) :
    (⟨s,some seed.instruction⟩ : Node n).debt =
      s.k^3-((univ.filter (fun i => side i=true)).card^3+
             (univ.filter (fun i => side i=false)).card^3) := rfl

/-- With the global schedule, the preceding parent's actual margin meets the
fine-precision requirement in its prescribed child. -/
theorem ChildPlan.inherited_ready {b parent : ℕ}
    (seed : ChildPlan (fun i j => s.graph i (s.incumbent j))
      (fun i j => s.fixedAmount i (s.incumbent j)) side (Stage.tolerance s.k) (Schedule.lambda b parent^15))
    (v : Fin n → Valuation) (eligible : Eligible v s) (positive : ∀ i, 0 < total i s.bank)
    (hp : 0 < parent) (half : parent ≤ 2*s.k) :
    (⟨s,some seed.instruction⟩ : Node n).ready b v := by
  have pos := Schedule.positive b parent hp
  have tiny : Schedule.lambda b parent ≤ 3/4 := by
    have room := Schedule.below_tolerance b parent hp
    have k : 1 ≤ (parent:ℝ) := by exact_mod_cast hp
    have big : (2:ℝ) ≤ 1000*parent := by linarith
    have den := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) big 12
    change Schedule.lambda b parent ≤ 1/(1000*(parent:ℝ))^12 at room
    apply room.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    norm_num at den
    linarith
  have small := (pow_le_pow_of_le_one pos.le (tiny.trans (by norm_num)) (by decide : 1 ≤ 15))
  rw [pow_one] at small
  exact seed.instructed_ready b v eligible positive (pow_pos pos _) (small.trans tiny)
    (Schedule.inherited s.positive hp half)

end
end Cake.SingleLog.PhysicalSplit
